"""Pool comparator: use all original columns from verified regional witnesses."""
import collections,itertools,json,sys,time
from pathlib import Path
from check_pnp_bidi_mixed_owner_gain_20261215 import solve,verify
P=Path(__file__).resolve().parent

def run(path,tag):
    sys.path.insert(0,str(path))
    from check_pnp_bidi_adaptive_lifted_master_20261214 import SAT
    C=json.loads((path/'columns.json').read_text());X=json.loads((path/'incumbent.json').read_text());z=json.loads((P/'recombined.json').read_text());D=collections.defaultdict(set)
    for e in z:D[e['source']['file']].update(e['L']+e['R'])
    B=sorted(set(X)|(set().union(*D.values()) if tag=='all' else D[f'paired-full-{tag}.json']));ix={j:i for i,j in enumerate(B)};s=SAT(len(B));t=time.monotonic()
    for r in range(192):
        a=[ix[j] for j in B if r in C[j]];s.add([(j,True) for j in a])
        for j,k in itertools.combinations(a,2):s.add([(j,False),(k,False)])
    try:r,w,clock,_,reason=s.check(10000000,8000)
    finally:s.close()
    W=None if w is None else [B[j] for j in w]
    if W is not None:assert sorted(r for j in W for r in C[j])==list(range(192))
    return dict(tag=tag,bank=B,status='WITNESS' if r==1 else 'UNSAT_UNVERIFIED' if r==-1 else 'UNKNOWN',witness=W,clauses=s.count,rlimit=clock,reason=reason,seconds=time.monotonic()-t)
if __name__=='__main__':
    z=run(Path(sys.argv[1]),sys.argv[2]);(P/('pool-'+sys.argv[2]+'.json')).write_text(json.dumps(z));print(json.dumps({k:v for k,v in z.items() if k!='bank'}),len(z['bank']))
