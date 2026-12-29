"""Bounded immutable-row W99 interval replay; no physical source admission."""
import argparse,hashlib,json,os,subprocess,sys
from pathlib import Path
import numpy as np


def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def atomic(p,data):
    tmp=p.with_suffix('.tmp');tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(p)

def main():
    p=argparse.ArgumentParser();p.add_argument('--source',type=Path,required=True);p.add_argument('--shared',type=Path,required=True);p.add_argument('--work',type=Path,required=True);p.add_argument('--timeout',type=int,default=90);p.add_argument('--rounds',type=int,default=1);a=p.parse_args()
    if not 1<=a.timeout<=90 or not 1<=a.rounds<=64:p.error('timeout 1..90, rounds 1..64')
    src,shared,work=a.source.resolve(),a.shared.resolve(),a.work.resolve();work.mkdir(parents=True,exist_ok=True)
    checker=Path(__file__).with_name('check_engineered_gravity_w99_bulk_interval.py')
    with np.load(src,allow_pickle=False) as f:
        ident=str(f['identity']);shape=(len(f['t']),len(f['k']),len(f['n']));assert f['Q'].shape==shape+(5,5)
    total=int(np.prod(shape));pin=dict(source_sha256=sha(src),shared_sha256=sha(shared),identity=ident,checker_sha256=sha(checker),runner_sha256=sha(Path(__file__)),shape=list(shape),total=total)
    spec=work/'identity.json'
    if spec.exists():assert json.loads(spec.read_text())==pin,'stale interval replay workspace'
    else:
        assert not list(work.glob('row-*.json')),'unowned row receipts'
        atomic(spec,pin)
    def stable():assert sha(src)==pin['source_sha256'] and sha(shared)==pin['shared_sha256'] and sha(checker)==pin['checker_sha256'],'input or implementation changed'
    def verify(path,index):
        r=json.loads(path.read_text());v=r['actual'];assert r['controls']==6 and not r['source_admission'] and not r['physical_admission']
        assert v['index']==index and v['total']==total and all(v[k]==pin[k] for k in ('source_sha256','shared_sha256','identity'))
    done=[];spent=0
    for i in range(total):
        row=work/('row-%06d.json'%i)
        stable()
        if row.exists():verify(row,i);done.append(i);continue
        if spent>=a.rounds:break
        spent+=1;pending=work/('pending-%06d.json'%i);pending.unlink(missing_ok=True)
        with (work/('row-%06d.log'%i)).open('w') as log:
            try:res=subprocess.run([sys.executable,str(checker),'--source',str(src),'--shared',str(shared),'--index',str(i),'--receipt',str(pending)],stdout=log,stderr=subprocess.STDOUT,timeout=a.timeout,env={**os.environ,'OPENBLAS_NUM_THREADS':'1'})
            except subprocess.TimeoutExpired:
                pending.unlink(missing_ok=True);atomic(work/'ledger.json',dict(pin=pin,done=done,status='row_timeout',blocked_index=i,source_admission=False));raise SystemExit(124)
        if res.returncode:
            pending.unlink(missing_ok=True);atomic(work/'ledger.json',dict(pin=pin,done=done,status='row_refused',blocked_index=i,source_admission=False));raise SystemExit(res.returncode)
        stable();verify(pending,i);pending.replace(row);done.append(i)
        atomic(work/'ledger.json',dict(pin=pin,done=done,status='partial',source_admission=False))
    stable();status='finite_point_coverage_complete' if len(done)==total else 'partial'
    atomic(work/'ledger.json',dict(pin=pin,done=done,status=status,source_admission=False,physical_admission=False))
    print(status,len(done),'/',total,flush=True)
if __name__=='__main__':main()
