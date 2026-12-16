import json,time,itertools,sys
from check_pnp_bidi_collective_implication_20261215 import *
from check_pnp_bidi_adaptive_lifted_master_20261214 import SAT

def acquired(src,X,d,E):
    F=[]
    for tag,B in [('full',range(src.m)),('conditioned',d['bank'])]:
        a=json.loads((P/(tag+'-collapse-root.json')).read_text());z=a['records'][0]['run'];replay(src.C,src.n,B,E,z)
        for e in z['events']:
            for q in (e['steps'] if e['kind']=='absorb-batch' else []):F.append(tuple(q['learned']))
    return list(dict.fromkeys(F))

def run(mode):
    src,X,d,E=actual();F=acquired(src,X,d,E);s=SAT(src.m);t=time.monotonic();Q=src.rows if mode=='direct' else E if mode=='inventory' else E+F;Q=list(dict.fromkeys(Q));pairs=sorted({(j,k) for p in src.post for j,k in itertools.combinations(ids(p),2)})
    for j,k in pairs:s.add([(j,False),(k,False)])
    for c in Q:s.add([(l//2,bool(l&1)) for l in c])
    try:r,W,clock,stat,reason=s.check(10000000,12000)
    finally:s.close()
    if W is not None:assert sorted(r for j in W for r in src.C[j])==list(range(src.n))
    out=dict(mode=mode,status='WITNESS' if r==1 else 'UNSAT_UNVERIFIED' if r==-1 else 'UNKNOWN',witness=W,rlimit=clock,reason=reason,seconds=time.monotonic()-t,baseInventory=len(E),newDistinct=len(set(F)-set(E)),assertions=len(pairs)+len(Q),literals=sum(map(len,Q))+2*len(pairs))
    print(json.dumps(out));(P/(mode+'-sat.json')).write_text(json.dumps(out))
if __name__=='__main__':run(sys.argv[1])
