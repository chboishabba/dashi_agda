"""Exact raw Hunter census and disjoint-interior conditional contraction.
Run in scripts/ with existing owners; 90s outer timeout. No SAT oracle.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
from fractions import Fraction
import json
from check_pnp_affine_normal_components import canon, cnf_flats, Budget, satisfies
from check_pnp_adaptive_signed_escape import certificate, reopen, lower, point, forest


def root(F,n):
    # Raw occurrence census: exact maximum-weight forest, not a 1/32 assumption.
    A=[]
    for c in F:
        p=sum(1<<(l-1) for l in set(c) if l>0)
        q=sum(1<<(-l-1) for l in set(c) if l<0)
        if not p&q:A.append((p,q))
    singles=sum(1<<(n-(p|q).bit_count()) for p,q in A)
    buckets=defaultdict(list)
    for i,(p,q) in enumerate(A):
        for j,(r,s) in enumerate(A[:i]):
            if not (p&s or q&r):buckets[(p|q|r|s).bit_count()].append((i,j))
    par=list(range(len(A)))
    def find(i):
        while i!=par[i]:i=par[i]
        return i
    overlap=0
    for k in sorted(buckets):
        for i,j in buckets[k]:
            a,b=find(i),find(j)
            if a!=b:par[a]=b;overlap+=1<<(n-k)
    return (1<<n)-singles+overlap


def valid(F,x):
    return all(any((x>>(abs(l)-1)&1)==int(l>0) for l in c) for c in F)


def source(n,m,rng,planted):
    w=tuple(rng.randrange(2) for _ in range(n));F=[]
    for _ in range(m):
        c=tuple((j+1)*rng.choice((-1,1)) for j in rng.sample(range(n),3))
        if planted and not any(w[abs(l)-1]==int(l>0) for l in c):c=(-c[0],)+c[1:]
        F.append(c)
    return tuple(F)


def batch(F,n,blocks,B,boundary_cap=2):
    """Uniform local receipts, original retained boundary, no cross-interior factor."""
    if any(not I or any(not 0<=i<n for i in I) for I in blocks) or any(not 1<=abs(l)<=n for c in F for l in c):raise ValueError('source')
    owner={i:j for j,I in enumerate(blocks) for i in I}
    if len(owner)!=sum(map(len,blocks)):raise ValueError('overlap')
    groups=[[] for _ in blocks]; keep=[]
    for c in F:
        B.pay('batch_source',1+len(c));ids={owner[i] for l in c if (i:=abs(l)-1) in owner}
        if len(ids)>1:return None
        if ids:groups[next(iter(ids))].append(c)
        else:keep.append(c)
    receipts=[]
    for I,G in zip(blocks,groups):
        S=sorted({abs(l)-1 for c in G for l in c}-set(I));J=S+list(I);ix={v:j for j,v in enumerate(J)}
        if len(S)>boundary_cap:return None
        H=cnf_flats(tuple(tuple((ix[abs(l)-1]+1)*(1 if l>0 else -1) for l in c) for c in G))
        d=len(S);k=len(I)
        def envelope(M,d,B):
            B.pay('batch_boundary_cells',(1<<d)*(1+len(M)))
            return min(point(M,y) for y in range(1<<d))
        q=certificate(d+k,H,tuple(1<<(d+i) for i in range(k)),B,envelope=envelope)
        if q is None or q[0]:return None
        receipts.append((S,I,q[1]))
    return tuple(keep),receipts


def discover(F,n,B,interior_cap=8,boundary_cap=2):
    """Greedy source separator; bounded discovery, not an optimal-width oracle."""
    S=set();scopes=[{abs(l)-1 for l in c} for c in F]
    for _ in range(boundary_cap+1):
        B.pay('batch_discovery',1+n+sum(1+len(c) for c in F))
        par=list(range(n));degree=Counter()
        def find(i):
            while par[i]!=i:i=par[i]
            return i
        for G in scopes:
            H=sorted(G-S);degree.update(H)
            for i in H[1:]:par[find(i)]=find(H[0])
        parts=defaultdict(list)
        for i in range(n):
            if i not in S:parts[find(i)].append(i)
        if max(map(len,parts.values()),default=0)<=interior_cap:
            return batch(F,n,tuple(tuple(I) for I in parts.values()),B,boundary_cap)
        if len(S)==boundary_cap:break
        S.add(max((i for i in range(n) if i not in S),key=lambda i:(degree[i],-i)))
    return None


def reopen_batch(F,n,P,x,B):
    G,R=P
    if not valid(G,x):return None
    for S,I,r in R:
        # Existing coordinates() picks retained standard axes in this chart.
        assert r[0]==tuple(1<<i for i in range(len(S)))
        y=sum((x>>i&1)<<j for j,i in enumerate(S));v=reopen(r,y,B)
        for j,i in enumerate(I):x=(x&~(1<<i))|((v>>(len(S)+j)&1)<<i)
    B.pay('batch_reopen',1+n+sum(map(len,F)));assert valid(F,x)
    return x


def main():
    rows=[];C=Counter();rng=Random(3693302)
    # Exact Section51 3SAT stream (same order and seed), then independent density grid.
    for n in (12,20,32,48,72,96):
        for planted in (False,True):
            sources=[source(n,round(4.26*n),rng,planted) for _ in range(8)]
            vals=[root(F,n) for F in sources]
            for F in sources:
                P=discover(F,n,Budget(10**7));C['random_discovery_attempts']+=1
                if P is not None:C['random_discovery_admitted']+=1
            rows.append(dict(cohort='section51',n=n,density=4.26,planted=planted,positive=sum(v>0 for v in vals),total=len(vals),max=str(Fraction(max(vals),1<<n))))
    rng=Random(3697801)
    for n in (8,16,32,64):
        for a in (.25,.5,1,2,4.26):
            vals=[root(source(n,round(a*n),rng,False),n) for _ in range(12)]
            rows.append(dict(cohort='density',n=n,density=a,positive=sum(v>0 for v in vals),total=len(vals),max=str(Fraction(max(vals),1<<n))))
    # Small independent exact rank-count comparison with actual forest owner.
    for n in range(3,8):
        for _ in range(20):
            F=source(n,12,rng,False);H=cnf_flats(F);T=forest(H,n,Budget(1000000))
            L=(1<<n)-sum(1<<(n-len(A)) for A in H)+sum(1<<(n-len(A)) for _,_,A in T)
            assert root(F,n)==L;C['forest_parity']+=1
    # Connected nonlinear family: five distinct forbidden triples per private pair.
    # h=0 leaves 11 only; h=1 leaves 00 and 11. No units or pure literals.
    for b in (1,2,4,8,16,32,64,128):
        n=1+2*b;I=[(1+2*i,2+2*i) for i in range(b)];F=[]
        for a,c in I:
            for h,u,v in ((0,0,0),(0,0,1),(0,1,0),(1,0,1),(1,1,0)):
                F.append(tuple((j+1)*(1-2*z) for j,z in ((0,h),(a,u),(c,v))))
        F=tuple(F);B=Budget(10**7);P=batch(F,n,I,B);assert P is not None and P[0]==()
        if b>=8:
            P=discover(F,n,B);assert P is not None and P[0]==()
            assert len(P[1])==b;C['source_discovered_batches']+=1
        for h in (0,1):
            x=reopen_batch(F,n,P,h,B);assert x&1==h;C['batch_reopens']+=1
        if b>=4:assert root(F,n)<=0;C['negative_root_batches']+=1
        if b<=4:
            for h in (0,1):
                assert any(valid(F,x) for x in range(h,1<<n,2));C['independent_boundary_checks']+=1
        C['block_receipts']+=b
    # Cross-interior edge must be refused; impossible local fibre must be refused.
    assert batch(((2,3),),3,[(1,),(2,)],Budget(1000)) is None
    assert batch(((2,),(-2,)),2,[(1,)],Budget(1000)) is None
    print(json.dumps(dict(status='PASS',rows=rows,stats=dict(C)),sort_keys=True))


if __name__=='__main__':main()
