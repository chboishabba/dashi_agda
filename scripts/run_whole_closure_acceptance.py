"""Local checkpointed acceptance. No checkout, install, network or CI actions."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parents[1]
REFERENCES=(
    'check_shor_native_general_cyclotomic.py',
    'check_shor_native_all_order_family.py',
    'check_shor_native_normalized_authority.py',
    'check_shor_folded_phase_partition.py',
    'check_shor_gauss_folded.py',
    'check_cut60_reference_acceptance.py',
    'check_cut85_partial_close_regression.py',
    'check_cut86_coherent_rank_regression.py',
    'check_cut87_shared_gram_regression.py',
    'check_cut88_basis_components_regression.py',
    'check_whole_normalization.py',
    'check_whole_retained_execution.py',
    'check_shor_original_execution.py',
)
NATIVE=(
    'DASHI/Crypto/UnifiedBoundedRecoveryValidation.agda',
    'DASHI/Crypto/ShorNativeFourierMassValidation.agda',
)


def command(args,cwd=ROOT):
    return subprocess.check_output(args,cwd=cwd,text=True,timeout=90).strip()


def fingerprint(scope):
    if command(['git','status','--porcelain','--untracked-files=all']):
        raise RuntimeError('acceptance requires a clean tracked source tree')
    record={'head':command(['git','rev-parse','HEAD']),
            'submodules':command(['git','submodule','status','--recursive']),
            'scope':scope,'python':sys.executable,'python_version':sys.version,
            'platform':platform.platform()}
    if scope in ('agda','native-receipt'):
        path=shutil.which('agda')
        if not path:raise RuntimeError('Agda unavailable; native acceptance is blocked')
        record['agda']=path;record['agda_version']=command([path,'--version'])
    if scope in ('reference','native-receipt'):
        import sympy
        record['sympy']=sympy.__version__
    if scope=='native-receipt':
        path=shutil.which('ghc')
        if not path:raise RuntimeError('GHC unavailable; native exporter compilation blocked')
        record['ghc']=path;record['ghc_version']=command([path,'--version'])
    return record


def plan(scope,dest=None):
    if scope=='reference':return [(p,[sys.executable,'scripts/'+p]) for p in REFERENCES]
    if scope=='native-receipt':
        # Export goes directly to the stage-3 log, then the independent
        # consumer reads that exact file. No reference-generated receipt.
        dest=dest or Path('/tmp/shor-native-receipt-plan.json')
        build=dest.with_name(dest.stem+'.native-build')
        mod='DASHI/Crypto/ShorNativeReceiptExport.agda'
        exe=build/'ShorNativeReceiptExport'
        raw=dest.with_name(dest.stem+'.stage-3.log')
        derived=dest.with_name(dest.stem+'.mass.json')
        certificate=dest.with_name(dest.stem+'.certificate.lean')
        return [
            ('native-receipt-kernel',['agda','-l','dashi-agda',mod]),
            ('native-receipt-compile',['agda','-l','dashi-agda','--compile',
                                      '--compile-dir='+str(build),mod]),
            ('native-receipt-export',[str(exe)]),
            ('native-receipt-independent-check',[sys.executable,
                 'scripts/check_shor_native_receipt.py',str(raw),'--derived-mass-receipt',str(derived)]),
            ('native-receipt-lean-source',[sys.executable,
                 'scripts/emit_shor_native_lean_certificate.py',str(raw),str(derived),str(certificate)])]
    return [(p,['agda','-l','dashi-agda',p]) for p in NATIVE]


def save(path,receipt):
    tmp=path.with_suffix('.tmp')
    with tmp.open('w',encoding='utf8') as f:
        json.dump(receipt,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
    tmp.replace(path)


def file_hash(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1024*1024),b''):h.update(block)
    return h.hexdigest()

def run_stage(cmd,log):
    # Terminate the entire local compiler process group on timeout,
    # including GHC children. A timeout never becomes acceptance.
    with log.open('wb') as f:
        try:
            with subprocess.Popen(cmd,cwd=ROOT,stdout=f,stderr=subprocess.STDOUT,
                                  start_new_session=True) as proc:
                try:
                    code=proc.wait(timeout=90)
                    return code,'PASS' if code==0 else 'FAIL'
                except subprocess.TimeoutExpired:
                    try:os.killpg(proc.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    proc.wait()
                    return None,'TIMEOUT'
        except OSError as e:
            f.write(str(e).encode())
            return None,'BLOCKED'

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--scope',choices=('reference','agda','native-receipt'),default='reference')
    p.add_argument('--plan',action='store_true')
    p.add_argument('--checkpoint',type=Path)
    p.add_argument('--resume',action='store_true')
    p.add_argument('--stage',action='append',help='select exact stage name(s)')
    a=p.parse_args();steps=plan(a.scope,a.checkpoint.resolve() if a.checkpoint else None)
    if a.scope=='native-receipt' and a.stage:p.error('native receipt acceptance requires the ordered full pipeline')
    if a.stage:
        if not set(a.stage)<=set(n for n,_ in steps):p.error('unknown stage')
        steps=[(n,c) for n,c in steps if n in a.stage]
    if a.plan:
        print(json.dumps({'scope':a.scope,'timeout_seconds_per_stage':90,'steps':steps,
                          'lean':'separate pinned environment required; not checked here'},indent=2));return 0
    if a.checkpoint is None:p.error('supply a checkpoint path outside the repository')
    dest=a.checkpoint.resolve()
    if dest==ROOT or ROOT in dest.parents:p.error('checkpoint must be outside source tree')
    dest.parent.mkdir(parents=True,exist_ok=True)
    if a.scope=='native-receipt':
        dest.with_name(dest.stem+'.native-build').mkdir(parents=True,exist_ok=True)
    record=fingerprint(a.scope);record['steps']=steps
    # JSON round trip normalizes tuples for literal receipt comparison.
    record=json.loads(json.dumps(record))
    if dest.exists():
        if not a.resume:raise RuntimeError('checkpoint already exists; choose a new path or resume')
        receipt=json.loads(dest.read_text())
        if receipt['identity']!=record:raise RuntimeError('checkpoint identity mismatch')
    else:receipt={'identity':record,'stages':{},'status':'INCOMPLETE'}
    for i,(name,cmd) in enumerate(steps,1):
        previous=receipt['stages'].get(name,{})
        if a.scope=='reference' and previous.get('status')=='PASS':
            f=Path(previous['log'])
            if f.is_file() and file_hash(f)==previous['log_sha256']:
                print(f'{i}/{len(steps)} {name}: retained PASS',flush=True);continue
        print(f'{i}/{len(steps)} {name}: start',flush=True)
        log=dest.with_name(dest.stem+f'.stage-{i}.log');start=time.monotonic()
        receipt['status']='INCOMPLETE';receipt['stages'][name]={'status':'RUNNING'};save(dest,receipt)
        if a.scope=='native-receipt':
            exe=dest.with_name(dest.stem+'.native-build')/'ShorNativeReceiptExport'
            if name=='native-receipt-compile':
                exe.unlink(missing_ok=True)
            if name=='native-receipt-export':
                expected=receipt['stages']['native-receipt-compile'].get('executable_sha256')
                if not exe.is_file() or file_hash(exe)!=expected:
                    receipt['stages'][name]={'status':'BLOCKED','reason':'compiled executable identity mismatch'}
                    save(dest,receipt);return 1
            if name=='native-receipt-independent-check':
                export=receipt['stages']['native-receipt-export']
                raw=Path(export['log'])
                if not raw.is_file() or file_hash(raw)!=export['log_sha256']:
                    receipt['stages'][name]={'status':'BLOCKED','reason':'native export identity mismatch'}
                    save(dest,receipt);return 1
            if name=='native-receipt-independent-check':
                dest.with_name(dest.stem+'.mass.json').unlink(missing_ok=True)
            if name=='native-receipt-lean-source':
                raw=Path(receipt['stages']['native-receipt-export']['log'])
                mass=dest.with_name(dest.stem+'.mass.json')
                expected=receipt['stages']['native-receipt-independent-check'].get('mass_sha256')
                if (not raw.is_file() or file_hash(raw)!=receipt['stages']['native-receipt-export']['log_sha256']
                    or not mass.is_file() or file_hash(mass)!=expected):
                    receipt['stages'][name]={'status':'BLOCKED','reason':'receipt identity mismatch'}
                    save(dest,receipt);return 1
                dest.with_name(dest.stem+'.certificate.lean').unlink(missing_ok=True)
        code,status=run_stage(cmd,log)
        receipt['stages'][name]={'status':status,'exit':code,'wall_seconds':time.monotonic()-start,
                                 'log':str(log),'log_sha256':file_hash(log)}
        if a.scope=='native-receipt' and name=='native-receipt-compile' and status=='PASS':
            exe=dest.with_name(dest.stem+'.native-build')/'ShorNativeReceiptExport'
            if not exe.is_file():
                status='BLOCKED';receipt['stages'][name]['status']=status
            else:
                receipt['stages'][name]['executable_sha256']=file_hash(exe)
        if a.scope=='native-receipt' and status=='PASS':
            outputs={'native-receipt-independent-check':('mass_sha256','.mass.json'),
                     'native-receipt-lean-source':('certificate_sha256','.certificate.lean')}
            if name in outputs:
                field,suffix=outputs[name];output=dest.with_name(dest.stem+suffix)
                if not output.is_file():
                    status='BLOCKED';receipt['stages'][name]['status']=status
                else:receipt['stages'][name][field]=file_hash(output)
        save(dest,receipt);print(f'{i}/{len(steps)} {name}: {status}',flush=True)
        if status!='PASS':return 1
    if fingerprint(a.scope)!= {k:v for k,v in record.items() if k!='steps'}:
        raise RuntimeError('source or environment identity changed during acceptance')
    receipt['status']='SELECTED_'+a.scope.upper()+'_PASS'
    receipt['not_claimed']=['Lean kernel acceptance','universal native SelectedFamilyLaw',
                            'original end-to-end resource comparison','whole-programme closure']
    save(dest,receipt);print(receipt['status'],flush=True);return 0

if __name__=='__main__':raise SystemExit(main())
