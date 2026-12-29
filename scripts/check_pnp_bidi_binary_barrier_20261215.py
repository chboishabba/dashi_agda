"""Three shifted original triple partitions: a binary-closure obstruction.
The family is easy to solve; this is not a general complexity lower bound.
"""
import itertools,json
from pathlib import Path
from check_pnp_bidi_irreducible_core_20261215 import Source,bits,ids,run,verify
P=Path(__file__).resolve().parent

def cycle(k):
    n=3*k;assert k>=2
    return [[j,(j+1)%n,(j+2)%n] for j in range(n)]

def check():
    out=[]
    for k in (2,4,8,16,32,64):
        C=cycle(k);n=len(C);s=Source(C,n);A=(1<<n)-1;W=[set(range(t,n,3)) for t in range(3)]
        assert len({frozenset(c) for c in C})==n
        assert all(sorted(r for j in w for r in C[j])==list(range(n)) for w in W)
        assert not any(W[i]&W[j] for i,j in itertools.combinations(range(3),2))
        # The three witnesses satisfy every valid binary consequence, and
        # their coordinatewise majority does also (even with aux variables).
        sat=lambda c,w:any((l//2 in w)==bool(l&1) for l in c)
        Q=[c for l in range(2*n) for q in range(l,2*n) if all(sat((l,q),w) for w in W) for c in [(l,q)]]
        assert all(sat(c,set()) for c in Q)
        z=run(s,A,0,s.rows,1000,3,True);v=verify(C,n,A,0,s.rows,z)
        assert z['status']=='WITNESS' and z['T']['core']==n and z['T']['components']==1 and z['T']['largest']==n
        assert all(len(d)==3 for d in z['core'])
        out.append(dict(rows=n,columns=n,witnesses=[sorted(w) for w in W],binaryConsequences=len(Q),core=n,components=1,searchNodes=z['T']['nodes']))
    # A disjoint union should factor, despite using the very same local barrier.
    C=cycle(3);C=C+[[r+9 for r in c] for c in C];s=Source(C,18);A=(1<<len(C))-1
    z=run(s,A,0,s.rows,1000,3,True);verify(C,18,A,0,s.rows,z);assert z['status']=='WITNESS' and z['T']['components']==2
    return dict(cycles=out,splitControl=z['T'])
if __name__=='__main__':print(json.dumps(check()))
