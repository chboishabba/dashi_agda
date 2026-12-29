"""Small exact stream-merge oracle replay; ordinary oracle work not free."""
from itertools import product
from collections import Counter
import json

def evaluate(n, code, x):
    gates,out=code; v=[0,1]+[(x>>j)&1 for j in range(n)]
    for a,b,op in gates: v.append((op>>(2*v[a]+v[b]))&1)
    return v[out]

def family(n,s):
    N=1<<n; M=(1<<N)-1
    v=[0,M]+[sum(((x>>j)&1)<<x for x in range(N)) for j in range(n)]
    F={}
    def visit(v,g):
        for i,y in enumerate(v): F.setdefault(y,(g,i))
        if len(g)==s:return
        for a,b,op in product(range(len(v)),range(len(v)),range(16)):
            z=sum(((op>>(2*((v[a]>>x)&1)+((v[b]>>x)&1)))&1)<<x for x in range(N))
            visit(v+[z],g+((a,b,op),))
    visit(v,());return F

def campaign():
    C=Counter(); rows=[]
    for n in range(1,4):
        N=1<<n
        for s in range(3):
            F=family(n,s); assert len(F)==((3,4,4),(4,16,16),(5,38,152))[n-1][s]
            candidates=tuple(F.values())
            for y,c in F.items(): assert sum(evaluate(n,c,x)<<x for x in range(N))==y
            # Each invocation is a short query (old circuit, prefix length, block).
            # Exhaustive evaluator implements the answer, not an assumed cheap ordinary step.
            def oracle(old,k,bits):
                C['queries']+=1
                for cand in candidates:
                    C['candidate_probes']+=1
                    ok=True
                    for j in range(k):
                        C['coordinate_checks']+=1
                        if evaluate(n,cand,j)!=evaluate(n,old,j):ok=False;break
                    if not ok:continue
                    for j,bit in enumerate(bits,k):
                        C['coordinate_checks']+=1
                        if evaluate(n,cand,j)!=bit:ok=False;break
                    if ok:return cand
                return None
            for y in range(1<<N):
                for B in range(1,N+1):
                    old=candidates[0];k=0
                    while k<N and old is not None:
                        bits=tuple((y>>j)&1 for j in range(k,min(k+B,N)))
                        old=oracle(old,k,bits);k+=len(bits)
                        mask=(1<<k)-1
                        assert (old is not None)==any((f&mask)==(y&mask) for f in F)
                        if old is not None:assert all(evaluate(n,old,j)==((y>>j)&1) for j in range(k))
                        C['prefix_checks']+=1
                    assert (old is not None)==(y in F);C['streams']+=1
            rows.append(dict(n=n,s=s,N=N,support=len(F)))
    return dict(status='PASS',stats=dict(C),rows=rows,scope='Finite exact oracle answers; enumeration/cache construction and query internals not unit-cost ordinary computation.')

if __name__=='__main__': print(json.dumps(campaign(),indent=2))
