"""Execute the actual Section50 marked producer on the width cohort.
Requires check_pnp_width_scaling_20261129.py and existing marked-mass owners.
Run with timeout 90s and assertions; per-case checkpoints and alarm.
"""
import hashlib,json,signal,sys,time
from pathlib import Path
from collections import Counter
from check_pnp_width_scaling_20261129 import cases,valid
from check_pnp_normal_marked_mass import marked_count
WORK=200000000
WIDTH=16
SECONDS=1
class Deadline(Exception):pass
def alarm(*args):raise Deadline()
def main():
    assert __debug__;signal.signal(signal.SIGALRM,alarm)
    base={r['id']:r for r in map(json.loads,Path(sys.argv[1]).read_text().splitlines())}
    out=Path(sys.argv[2]);source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();seen=set()
    if out.exists():
        for r in map(json.loads,out.read_text().splitlines()):assert r['script_sha256']==source;seen.add(r['id'])
    with out.open('a',buffering=1) as f:
        for name,kind,n,planted,F in cases():
            if name in seen:continue
            b=base[name];w=b['normal'];assert b['source_sha256']==hashlib.sha256(json.dumps(F,separators=(',',':')).encode()).hexdigest()
            t=time.perf_counter()
            if w['status']=='TREE_PREFLIGHT':q=dict(status='TREE_PREFLIGHT')
            elif w.get('greedy_width',0)>WIDTH:q=dict(status='WIDTH_PREFLIGHT')
            else:
                H=tuple((sum(1<<(l-1) for l in c),1) for c in F) if kind=='x3c' else ()
                O=tuple(tuple((1<<(l-1),0) for l in c) for c in F) if kind=='x3c' else ()
                G=tuple(tuple((1<<(abs(l)-1),int(l<0)) for l in c) for c in F) if kind=='3sat' else ()
                try:
                    signal.setitimer(signal.ITIMER_REAL,SECONDS)
                    q=marked_count(n,H,G,O,tuple(1<<i for i in range(n)),WORK,max_width=WIDTH)
                except Deadline:q=dict(status='TIME_REFUSAL')
                finally:signal.setitimer(signal.ITIMER_REAL,0)
                if q['status']=='UNKNOWN':q['status']='WIDTH_REFUSAL' if q['width']>WIDTH else 'WORK_REFUSAL'
                if q['status'] in ('WITNESS','EMPTY'):
                    assert (q['status']=='WITNESS')==(b['z3']['status']=='sat')
                    if b['frontier']['status']!='CENSORED':assert q['count']==int(b['frontier']['count'])
                    if q['status']=='WITNESS':assert valid(F,q['witness'],kind)
                    for i,cs in enumerate(q['marginals']):
                        assert sum(c for c,x in cs)==q['count']
                        for bit,(c,x) in enumerate(cs):
                            if c:assert valid(F,x,kind) and x>>i&1==bit
                    q['marginal_channels']=2*n
            q.pop('marginals',None)
            f.write(json.dumps(dict(id=name,family=kind,n=n,planted=planted,source_sha256=b['source_sha256'],script_sha256=source,ms=1000*(time.perf_counter()-t),**q),separators=(',',':'))+'\n')
    R=[json.loads(l) for l in out.read_text().splitlines()];print('cases',len(R),'sha256',source)
    for k in sorted({(r['family'],r['n']) for r in R if r['id']!='original30'}):print(k,dict(Counter(r['status'] for r in R if (r['family'],r['n'])==k and r['id']!='original30')))
    print('original',R[0]);print('totals',dict(Counter(r['status'] for r in R)))
if __name__=='__main__':main()
