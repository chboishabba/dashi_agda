"""Bounded, immutable whole-cell source budget coverage, per Fourier mode."""
import argparse,json,math,os,subprocess,sys
from pathlib import Path
import numpy as np
from check_engineered_gravity_w108_cell_budget import sha,assemble


def atomic(p,a):
    q=p.with_suffix('.tmp');q.write_text(json.dumps(a,indent=2)+'\n');q.replace(p)


def verify(r,pin,i):
    a=r['actual'];assert not r['source_admission'] and not r['physical_admission']
    assert a['source_sha256']==pin['source_sha256'] and a['identity']==pin['identity']
    assert a['flat_index']==i and a['total']==pin['total'] and a['level']==pin['level']
    idx=list(map(int,np.unravel_index(i,pin['shape'])));assert a['index']==idx
    t,k,n,st,sn=idx;want={'forcing_l2_sq','physical_source_l2_sq'}
    if t==0 and st==0:want.add('initial_bulk_energy')
    if n==0 and sn==0:
        want.update(('robin_l2_sq','robin_t_l2_sq','robin_sup_sq'))
        if t==0 and st==0:want.add('initial_wall_energy_upper')
    assert set(a['budget'])==want and all(math.isfinite(x) and x>=0 for x in a['budget'].values())
    return a


def collect(rows,pin):
    assert len(rows)==pin['total'],'incomplete cell coverage'
    modes=[[] for _ in range(pin['shape'][1])]
    for i,r in enumerate(rows):
        a=verify(r,pin,i);modes[a['index'][1]].append(a['budget'])
    return [assemble(v) for v in modes]


def selftest():
    pin=dict(source_sha256='s',identity='i',total=2,level=0,shape=[1,2,1,1,1])
    def row(i):return dict(source_admission=False,physical_admission=False,actual=dict(source_sha256='s',identity='i',flat_index=i,total=2,level=0,index=[0,i,0,0,0],budget=dict(forcing_l2_sq=i+1.,physical_source_l2_sq=2.,initial_bulk_energy=0.,robin_l2_sq=1.,robin_t_l2_sq=2.,robin_sup_sq=3.,initial_wall_energy_upper=4.)))
    a,b=row(0),row(1);v=collect([a,b],pin);assert v[0]['robin_sup_sq']==3 and v[1]['forcing_l2_sq']>=2
    for bad in ([a],[b,a],[a,a],[a,dict(b,source_admission=True)]):
        try:collect(bad,pin)
        except AssertionError:pass
        else:raise AssertionError('incomplete or incompatible coverage accepted')
    print('W108 cell coverage and four refusal controls PASS')


def main():
    p=argparse.ArgumentParser();p.add_argument('--source',type=Path);p.add_argument('--work',type=Path);p.add_argument('--level',type=int,default=0);p.add_argument('--rounds',type=int,default=1);p.add_argument('--timeout',type=int,default=90);p.add_argument('--selftest',action='store_true');a=p.parse_args()
    if a.selftest:selftest();return
    if not(a.source and a.work and 0<=a.level<=8 and 1<=a.rounds<=64 and 1<=a.timeout<=90):p.error('source/work and bounded level, rounds, timeout required')
    src,work=a.source.resolve(),a.work.resolve();work.mkdir(parents=True,exist_ok=True);root=Path(__file__).resolve().parent;checker=root/'check_engineered_gravity_w108_cell_budget.py';donor=root/'check_engineered_gravity_w99_bulk_interval.py'
    with np.load(src,allow_pickle=False) as f:identity=str(f['identity']);shape=[len(f['t'])-1,len(f['k']),len(f['n'])-1,2**a.level,2**a.level]
    paths={'source_sha256':src,'checker_sha256':checker,'runner_sha256':Path(__file__),'spline_sha256':donor};pin=dict(**{k:sha(v) for k,v in paths.items()},identity=identity,shape=shape,total=math.prod(shape),level=a.level)
    spec=work/'identity.json'
    if spec.exists():assert json.loads(spec.read_text())==pin,'stale work directory'
    else:assert not list(work.glob('cell-*.json'));atomic(spec,pin)
    def stable():assert all(sha(v)==pin[k] for k,v in paths.items()),'source or code changed'
    rows=[];spent=0
    for i in range(pin['total']):
        stable();r=work/('cell-%08d.json'%i)
        if not r.exists():
            if spent>=a.rounds:break
            spent+=1;q=r.with_suffix('.pending');q.unlink(missing_ok=True)
            with r.with_suffix('.log').open('w') as log:
                try:ret=subprocess.run([sys.executable,str(checker),'--source',str(src),'--index',str(i),'--level',str(a.level),'--receipt',str(q)],stdout=log,stderr=subprocess.STDOUT,timeout=a.timeout,env={**os.environ,'OPENBLAS_NUM_THREADS':'1'}).returncode
                except subprocess.TimeoutExpired:ret=124
            if ret:q.unlink(missing_ok=True);atomic(work/'ledger.json',dict(pin=pin,status='timeout' if ret==124 else 'refused',next_cell=i,source_admission=False,physical_admission=False));raise SystemExit(ret)
            stable();verify(json.loads(q.read_text()),pin,i);q.replace(r)
        z=json.loads(r.read_text());verify(z,pin,i);rows.append(z)
    stable();complete=len(rows)==pin['total'];status='represented_cell_coverage_complete' if complete else 'partial'
    if complete:assert len(list(work.glob('cell-*.json')))==pin['total']
    atomic(work/'ledger.json',dict(pin=pin,status=status,next_cell=len(rows),per_mode_budgets=collect(rows,pin) if complete else None,source_admission=False,physical_admission=False));print(status,len(rows),'/',pin['total'],flush=True)
if __name__=='__main__':main()
