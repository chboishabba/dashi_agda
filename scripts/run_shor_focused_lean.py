"""Focused local Lean acceptance using an existing pinned upstream project.
No lake update, checkout, download, build of dependencies or CI.
A missing dependency or incompatible toolchain is a blocker, not a pass.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import time

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'Docs/support/reference'
UPSTREAM='0c3e98c144796f99534f372b4aba977e6b76ee19'
MATHLIB='20bc12820422504f9e52ee6caebf8182a9015336'
TOOLCHAIN='leanprover/lean4:v4.34.0-rc1'
TARGETS=('OddPrimeSquareHistogramExact','ShorCertifiedAngleEnclosureExact','ShorJointPermutationRealizationExact',
         'ShorBornCumulativeWeldExact','ShorWireFourierPhaseExact',
         'ShorNativeMassProjectionExact')
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def command(args,cwd):
    return subprocess.check_output(args,cwd=cwd,text=True,timeout=90).strip()

def git(cwd,*args):
    return command(['git',*args],cwd)

def need(ok,message):
    if not ok:raise RuntimeError(message)

def source_order():
    seen=set();active=set();out=[]
    def visit(name):
        if name in seen:return
        need(name not in active,'local import cycle: '+name)
        p=SOURCE/(name+'.lean')
        need(p.is_file(),'missing local source '+name)
        active.add(name)
        for line in p.read_text().splitlines():
            if line.startswith('import '):
                for dep in line.split()[1:]:
                    if (SOURCE/(dep+'.lean')).is_file():visit(dep)
        active.remove(name);seen.add(name);out.append(name)
    for name in TARGETS:visit(name)
    return out

def save(path,receipt):
    tmp=path.with_suffix('.tmp')
    with tmp.open('w') as f:
        json.dump(receipt,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
    tmp.replace(path)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--upstream',type=Path,required=True,
                   help='existing checkout of adelic-spectral-zeta')
    p.add_argument('--checkpoint',type=Path,required=True)
    p.add_argument('--plan',action='store_true')
    p.add_argument('--resume',action='store_true')
    p.add_argument('--native-checkpoint',type=Path,
                   help='completed local native-receipt acceptance checkpoint at the same HEAD')
    a=p.parse_args()
    order=source_order()
    up=a.upstream.resolve();project=up/'formalization'
    dest=a.checkpoint.resolve()
    need(ROOT not in dest.parents and up not in dest.parents,
         'checkpoint must be outside source and upstream trees')
    native=a.native_checkpoint.resolve() if a.native_checkpoint else None
    if a.plan:
        print(json.dumps({'upstream':UPSTREAM,'mathlib':MATHLIB,'toolchain':TOOLCHAIN,
                          'modules':order,'native_certificate':str(native) if native else None,'timeout_seconds':90},indent=2));return
    need(shutil.which('lake') is not None,'lake unavailable')
    need(git(ROOT,'status','--porcelain','--untracked-files=all')=='','DASHI tree not clean')
    need(git(up,'rev-parse','HEAD')==UPSTREAM,'upstream revision mismatch')
    need(git(up,'status','--porcelain','--untracked-files=all')=='','upstream tree not clean')
    need((project/'lean-toolchain').read_text().strip()==TOOLCHAIN,'toolchain pin mismatch')
    manifest=project/'lake-manifest.json'
    packages=json.loads(manifest.read_text())['packages']
    mathlib=next(x for x in packages if x['name']=='mathlib')
    need(mathlib['rev']==MATHLIB,'Mathlib manifest mismatch')
    for pkg in packages:
        if pkg.get('rev'):
            checkout=project/'.lake/packages'/pkg['name']
            need(git(checkout,'rev-parse','HEAD')==pkg['rev'],
                 'dependency revision mismatch '+pkg['name'])
            need(git(checkout,'status','--porcelain','--untracked-files=all')=='',
                 'dependency tree not clean '+pkg['name'])
    # Require preexisting dependency artifacts. Do not build or fetch them.
    need((project/'.lake/build/lib/lean/MathlibUpstream/Analysis/DFT.olean').is_file(),
         'pinned upstream DFT olean missing')
    need((project/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean').is_file(),
         'pinned Mathlib olean missing')
    # lake env only after verifying existing dependency checkout identities.
    lean=command(['lake','env','lean','--version'],project)
    need('4.34.0-rc1' in lean,'actual Lean version mismatch')
    inherited=command(['lake','env','printenv','LEAN_PATH'],project)
    dest.parent.mkdir(parents=True,exist_ok=True)
    build=dest.with_name(dest.stem+'.olean')
    if a.resume:
        need(dest.is_file() and build.is_dir(),'resume requires existing checkpoint and build')
    else:
        need(not dest.exists() and not build.exists(),'choose fresh checkpoint/build path')
        build.mkdir()
    # Never accept arbitrary user-provided Lean source. Regenerate the
    # fixed template from the exact accepted public native bytes.
    generated=None
    native_identity=None
    if native is not None:
        need(native.is_file(),'native checkpoint missing')
        nr=json.loads(native.read_text())
        ni=nr['identity']
        need(nr['status']=='SELECTED_NATIVE-RECEIPT_PASS' and
             ni['scope']=='native-receipt' and ni['head']==git(ROOT,'rev-parse','HEAD'),
             'native checkpoint scope/head/status mismatch')
        stages=nr['stages']
        names=('native-receipt-kernel','native-receipt-compile','native-receipt-export',
               'native-receipt-independent-check','native-receipt-lean-source')
        for name in names:
            entry=stages[name]
            need(entry['status']=='PASS' and sha(Path(entry['log']))==entry['log_sha256'],
                 'native stage mismatch '+name)
        raw=native.with_name(native.stem+'.stage-3.log')
        mass=native.with_name(native.stem+'.mass.json')
        certificate=native.with_name(native.stem+'.certificate.lean')
        need(sha(raw)==stages[names[2]]['log_sha256'] and
             sha(mass)==stages[names[3]]['mass_sha256'] and
             sha(certificate)==stages[names[4]]['certificate_sha256'],
             'native artifact mismatch')
        generated=build/'ShorNativeConcreteCertificate.lean'
        scratch=build/'ShorNativeConcreteCertificate.tmp'
        scratch.unlink(missing_ok=True)
        import sys
        subprocess.run([sys.executable,str(ROOT/'scripts/emit_shor_native_lean_certificate.py'),
                        str(raw),str(mass),str(scratch)],cwd=ROOT,check=True,timeout=90)
        need(sha(scratch)==sha(certificate),'regenerated certificate differs')
        scratch.replace(generated)
        native_identity={'checkpoint_sha256':sha(native),'native_sha256':sha(raw),
                         'mass_sha256':sha(mass),'certificate_sha256':sha(generated)}
    dependency_artifacts=[project/'.lake/build/lib/lean/MathlibUpstream/Analysis/DFT.olean',
        project/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean']
    identity={'head':git(ROOT,'rev-parse','HEAD'),'upstream':UPSTREAM,
              'manifest_sha256':sha(manifest),'lean':lean,'upstream_path':str(up),
              'dependency_entry_hashes':{str(p):sha(p) for p in dependency_artifacts},
              'module_sha256':{n:sha(SOURCE/(n+'.lean')) for n in order},
              'native':native_identity}
    if a.resume:
        receipt=json.loads(dest.read_text())
        need(receipt['identity']==identity,'checkpoint identity mismatch')
    else:
        receipt={'identity':identity,'stages':{},'status':'INCOMPLETE'}
    env=os.environ.copy()
    # Lake paths can be relative to project; preserve that cwd.
    env['LEAN_PATH']=str(build)+os.pathsep+inherited
    retained=a.resume
    modules=[(n,SOURCE/(n+'.lean'),SOURCE) for n in order]
    if generated is not None:modules.append(('ShorNativeConcreteCertificate',generated,build))
    for i,(name,path,source_root) in enumerate(modules,1):
        log=dest.with_name(dest.stem+f'.{i}.log')
        cmd=['lake','env','lean','--root='+str(source_root),
             '-o',str(build/(name+'.olean')),str(path)]
        # lake env sets its own LEAN_PATH, so invoke env inside it.
        cmd=['lake','env','env','LEAN_PATH='+env['LEAN_PATH']]+cmd[2:]
        artifact=build/(name+'.olean')
        old=receipt['stages'].get(name,{})
        if retained and old.get('status')=='PASS' and artifact.is_file() and log.is_file() and \
                sha(artifact)==old.get('olean_sha256') and sha(log)==old.get('log_sha256'):
            print(f'{i}/{len(modules)} {name}: retained PASS',flush=True)
            continue
        # A failed or changed predecessor invalidates all later local
        # stages, even when their individual logs still exist.
        retained=False
        artifact.unlink(missing_ok=True)
        start=time.monotonic()
        receipt['status']='INCOMPLETE'
        receipt['stages'][name]={'status':'RUNNING'};save(dest,receipt)
        print(f'{i}/{len(order)} {name}: start',flush=True)
        with log.open('wb') as f:
            with subprocess.Popen(cmd,cwd=project,stdout=f,stderr=subprocess.STDOUT,
                                  start_new_session=True) as proc:
                try:rc=proc.wait(timeout=90);status='PASS' if rc==0 else 'FAIL'
                except subprocess.TimeoutExpired:
                    try:os.killpg(proc.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    proc.wait();rc=None;status='TIMEOUT'
        if status=='PASS' and (not (build/(name+'.olean')).is_file() or
             re.search(r'uses .sorry.|sorryAx',log.read_text(errors='replace'))):
            status='FAIL'
        receipt['stages'][name]={'status':status,'exit':rc,'seconds':time.monotonic()-start,
            'log':str(log),'log_sha256':sha(log),
            'olean_sha256':sha(artifact) if status=='PASS' else None}
        save(dest,receipt);print(name,status,flush=True)
        if status!='PASS':return 1
    need(git(ROOT,'rev-parse','HEAD')==identity['head'],'source changed')
    need(git(ROOT,'status','--porcelain','--untracked-files=all')=='','source changed')
    need(all(sha(SOURCE/(n+'.lean'))==h for n,h in identity['module_sha256'].items()),
         'module changed')
    need(git(up,'rev-parse','HEAD')==UPSTREAM and sha(manifest)==identity['manifest_sha256'],
         'upstream changed')
    need(all(sha(Path(p))==h for p,h in identity['dependency_entry_hashes'].items()),
         'dependency entry artifact changed')
    if native_identity is not None:
        need(sha(native)==native_identity['checkpoint_sha256'] and
             sha(raw)==native_identity['native_sha256'] and sha(mass)==native_identity['mass_sha256'] and
             sha(generated)==native_identity['certificate_sha256'],'native inputs changed')
    receipt['status']='FOCUSED_LEAN_NATIVE_CERTIFICATE_PASS' if native_identity else 'FOCUSED_LEAN_PASS'
    save(dest,receipt)
    print(receipt['status'],flush=True)
    return 0

if __name__=='__main__':raise SystemExit(main())
