"""Bounded W105 pair-group replay and exact endpoint assembly.
Coverage is not physical source admission; no original packet mutation.
"""
import argparse, hashlib, json, math, os, subprocess, sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np


def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def atomic(p,a):
    q=p.with_suffix('.tmp');q.write_text(json.dumps(a,indent=2)+'\n');q.replace(p)


def sum_tree(xs):
    a=xs[0]
    if isinstance(a,dict):
        assert all(isinstance(x,dict) and x.keys()==a.keys() for x in xs)
        return {k:sum_tree([x[k] for x in xs]) for k in a}
    assert isinstance(a,list) and all(isinstance(x,list) and len(x)==len(a) for x in xs)
    if len(a)==2 and all(isinstance(v,(int,float)) for v in a):
        assert all(all(isinstance(v,(int,float)) and math.isfinite(v) for v in x) and x[0]<=x[1] for x in xs)
        lo=sum(F(x[0]) for x in xs);hi=sum(F(x[1]) for x in xs)
        u,v=math.nextafter(float(lo),-math.inf),math.nextafter(float(hi),math.inf)
        assert math.isfinite(u) and math.isfinite(v)
        return [u,v]
    return [sum_tree([x[i] for x in xs]) for i in range(len(a))]


def verify_group(r,pin,row,start):
    assert not r['source_admission'] and not r['physical_admission']
    a=r['actual'];assert not a['source_admission'] and not a['physical_admission']
    assert all(a[k]==pin[k] for k in ('source_sha256','shared_sha256','checker_sha256','identity','row_total'))
    assert a['index']==row and a['pair_start']==start
    end,total=a['pair_end'],a['pair_total'];assert 0<=start<=end<=total and (end>start or total==0==start)
    assert set(a['lanes'])=={'raw','V','S','raw_bianchi','off_shell','contact','polarization','phase','donor_defect','split_defect','gauge_contact','gauge_bianchi','reduced_bianchi','reduced_defect'}
    return a


def assemble(groups):
    assert groups;first=groups[0];cursor=0;total=first['pair_total']
    for a in groups:
        assert all(a[k]==first[k] for k in ('source_sha256','shared_sha256','checker_sha256','identity','row_total','index','pair_total','t','k','n'))
        assert a['pair_start']==cursor and (a['pair_end']>cursor or total==0==cursor)
        cursor=a['pair_end'];assert cursor<=total
    assert cursor==total,'incomplete pair coverage'
    lanes=sum_tree([a['lanes'] for a in groups]);out={k:first[k] for k in ('source_sha256','shared_sha256','checker_sha256','identity','row_total','index','pair_total','t','k','n')}
    return dict(**out,groups=len(groups),lanes=lanes,source_admission=False,physical_admission=False)


def mid(x):
    a=np.asarray(x['real'],float);b=np.asarray(x['imag'],float)
    return a[...,0]/2+a[...,1]/2+1j*(b[...,0]/2+b[...,1]/2)


def selftest():
    # Signed cancellation without binary64 accumulation loss.
    assert sum_tree([[1e16,1e16],[1.,1.],[-1e16,-1e16]])[0]<=1<=sum_tree([[1e16,1e16],[1.,1.],[-1e16,-1e16]])[1]
    p=dict(source_sha256='s',shared_sha256='h',checker_sha256='c',identity='i',row_total=1,index=0,pair_total=2,t=1.,k=32.,n=0.)
    a=dict(**p,pair_start=0,pair_end=1,lanes={'test':{'real':[[1.,2.]],'imag':[[0.,0.]]}})
    b=dict(**p,pair_start=1,pair_end=2,lanes={'test':{'real':[[-3.,-2.]],'imag':[[0.,0.]]}})
    assert assemble([a,b])['lanes']['test']['real'][0][0]<-2
    for seq in ([a],[b,a],[a,a,b],[a,dict(b,source_sha256='wrong')]):
        try:assemble(seq)
        except AssertionError:pass
        else:raise AssertionError('gap/overlap/identity accepted')
    print('W105 assembly controls PASS (signed sum, complete coverage, four refusals)')


def main():
    p=argparse.ArgumentParser();p.add_argument('--source',type=Path);p.add_argument('--shared',type=Path);p.add_argument('--work',type=Path);p.add_argument('--timeout',type=int,default=90);p.add_argument('--rounds',type=int,default=1);p.add_argument('--pair-count',type=int,default=4);p.add_argument('--selftest',action='store_true');a=p.parse_args()
    if a.selftest:selftest();return
    if not all((a.source,a.shared,a.work)) or not(1<=a.timeout<=90 and 1<=a.rounds<=64 and 1<=a.pair_count<=64):p.error('source/shared/work and bounded timeout/rounds/pair-count required')
    src,shared,work=a.source.resolve(),a.shared.resolve(),a.work.resolve();work.mkdir(parents=True,exist_ok=True);checker=Path(__file__).with_name('check_engineered_gravity_w105_source_contact.py')
    with np.load(src,allow_pickle=False) as f:
        shape=(len(f['t']),len(f['k']),len(f['n']));identity=str(f['identity']);packet={k:f[k] for k in ('Q','gauge_quadratic','gauge_gradient','Q_reduced')}
    total=int(np.prod(shape));pin=dict(source_sha256=sha(src),shared_sha256=sha(shared),checker_sha256=sha(checker),runner_sha256=sha(__file__),identity=identity,row_total=total,shape=list(shape))
    spec=work/'identity.json'
    if spec.exists():assert json.loads(spec.read_text())==pin,'stale workspace'
    else:
        assert not list(work.glob('row-*')),'unowned groups';atomic(spec,pin)
    def stable():assert all(sha(path)==pin[key] for path,key in ((src,'source_sha256'),(shared,'shared_sha256'),(checker,'checker_sha256'),(Path(__file__),'runner_sha256'))),'changed source or implementation'
    done=[];spent=0
    for row in range(total):
        stable();groups=[];start=0;rd=work/('row-%06d'%row);rd.mkdir(exist_ok=True);pair_total=None
        while True:
            f=rd/('pair-%06d.json'%start)
            if not f.exists():
                if spent>=a.rounds:
                    atomic(work/'ledger.json',dict(pin=pin,done=done,next_row=row,next_pair=start,status='partial',source_admission=False));return
                spent+=1;pending=f.with_suffix('.pending.json');pending.unlink(missing_ok=True)
                cmd=[sys.executable,str(checker),'--source',str(src),'--shared',str(shared),'--index',str(row),'--pair-start',str(start),'--pair-count',str(a.pair_count),'--receipt',str(pending)]
                with f.with_suffix('.log').open('w') as log:
                    try:r=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT,timeout=a.timeout,env={**os.environ,'OPENBLAS_NUM_THREADS':'1'})
                    except subprocess.TimeoutExpired:pending.unlink(missing_ok=True);atomic(work/'ledger.json',dict(pin=pin,done=done,next_row=row,next_pair=start,status='group_timeout',source_admission=False));raise SystemExit(124)
                if r.returncode:pending.unlink(missing_ok=True);raise SystemExit(r.returncode)
                stable();verify_group(json.loads(pending.read_text()),pin,row,start);pending.replace(f)
            g=verify_group(json.loads(f.read_text()),pin,row,start)
            if pair_total is None:pair_total=g['pair_total']
            assert pair_total==g['pair_total'];groups.append(g);start=g['pair_end']
            if start==pair_total:break
        assert len(list(rd.glob('pair-*.json')))==len(groups),'unexpected duplicate/orphan groups'
        out=assemble(groups);i=np.unravel_index(row,shape);lanes=out['lanes'];v=mid(lanes['raw']['v']);s=mid(lanes['S']['v'])
        out['full_row_packet_midpoint_discrepancy']={key:float(np.max(abs(x-packet[key][i]))) for key,x in [('Q',v),('gauge_quadratic',mid(lanes['V']['v'])),('gauge_gradient',s),('Q_reduced',v-s)]}
        atomic(rd/'complete.json',out);done.append(row);print('W105 row',row+1,'/',total,flush=True)
    stable();atomic(work/'ledger.json',dict(pin=pin,done=done,status='finite_point_coverage_complete',source_admission=False,physical_admission=False))
if __name__=='__main__':main()
