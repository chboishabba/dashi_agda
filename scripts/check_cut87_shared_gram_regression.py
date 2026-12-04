"""Exact checks and matched logical counters for the Cut87 shared acquisition."""
from fractions import Fraction as Q
from random import Random
from itertools import product
from sympy import Matrix
from check_cut84_residual import State,Term,Refusal,ResidualObserver
from check_cut85_partial_close import pair_leakage,close_ready
from check_cut85_partial_close_regression import full
from check_cut86_coherent_rank import gram,_plan,_replay,reduce,key
from check_cut86_coherent_rank_regression import Budget
from check_cut87_shared_gram import ChartGram,factor_plan,local_reduce,Demand,bounds,select
from check_cut73_root_ticket import walk


def work(B):return sum(B.paid.values())
def fixture(m=31):
    r=m-1;v={(0,1):Q(2),(2,2):Q(1)};w={(1,0):Q(3),(2,2):Q(-1)}
    return State(m,(0,),[(Term(r),v),(Term(r,[(1,0)]),w),(Term(r,[(1,1)]),{(0,1):Q(1),(2,2):Q(2)})],Budget())
def route(S,B):
    m=S.m;O=ResidualObserver(S,tuple((i,i+m) for i in range(m)),B)
    N=O.read(());assert N>0
    p,lo,w,_=walk(2*m,N,N//2,O.read,O.advance)
    return Q(N,O.scale),p,Q(lo,O.scale),Q(w,O.scale)


def matched_route(S,U,B0,B1):
    m=S.m;groups=tuple((i,i+m) for i in range(m))
    A=ResidualObserver(S,groups,B0);C=ResidualObserver(U,groups,B1)
    def read(p):
        a,c=A.read(p),C.read(p);assert Q(a,A.scale)==Q(c,C.scale);return a
    def advance(x):A.advance(x);C.advance(x)
    N=read(());assert N>0
    walk(2*m,N,N//2,read,advance);assert A.reads==C.reads==1+4*m
    return A.reads


def main():
    B=Budget();rng=Random(87);checks=ranks=overlaps=0;old_cost=new_cost=0
    for m in (1,2,3):
        for _ in range(30):
            A=tuple(rng.sample(range(m),rng.randrange(m+1)));r=m-len(A);es=list(product(range(3),repeat=2*len(A)))
            ts=[(Term(r,[(rng.randrange(1<<r),rng.randrange(2)) for j in range(rng.randrange(r+1))],rng.randrange(1<<r),Q(rng.randrange(-3,4),3)),{e:Q(rng.randrange(-2,3),5) for e in es}) for _ in range(7)]
            S=State(m,A,ts,B);C=ChartGram(S,B);H=C.matrix(S,B)
            X=Budget();Y=Budget();old=_plan(S,H,X);new=factor_plan(S,H,Y)
            old_cost+=work(X);new_cost+=work(Y)
            n=len(S.terms);assert len(new.basis)==len(old.basis)==(Matrix([[t.value(x) for t,v in S.terms] for x in range(1<<r)]).rank() if n else 0);ranks+=1
            U=_replay(S,new,H,B,256);L,_=local_reduce(S,B);assert full(S)==full(U)==full(L);checks+=2*3**(2*m)
            assert C.leakage(S,B)==pair_leakage(S,B);overlaps+=len(A)
            T=State(m,A,[(t,{e:2*w for e,w in v.items()}) for t,v in S.terms],B)
            if key(T)==key(S):
                prior=B.paid.get('rank_overlap',0)
                assert C.leakage(T,B)==pair_leakage(T,B);overlaps+=len(A)
                assert B.paid.get('rank_overlap',0)==prior
            V,z,c=C.close(S,B);W,w,d=close_ready(S,B);assert z==w and c==d and full(V)==full(W);checks+=3**(2*m)
    print('small:',ranks,'ranks;',checks,'spectral comparisons;',overlaps,'pair norms; old/new factor logical',old_cost,new_cost,flush=True)
    # Source-local signed parent: restriction phase sign must survive normalization.
    S=State(3,(0,),[(Term(2,(),1),{(2,2):Q(3)}),(Term(2,[(1,0)]),{(0,1):Q(1)}),(Term(2,[(1,1)]),{(1,0):Q(2)})],B)
    U,removed=local_reduce(S,B);assert removed==1 and full(S)==full(U);checks+=729
    # Non-sibling Walsh identity (1 + character = 2 indicator) needs general factor.
    S=State(3,(0,),[(Term(2),{(2,2):Q(1)}),(Term(2,(),1),{(0,1):Q(1)}),(Term(2,[(1,0)]),{(1,0):Q(2)})],B)
    assert not local_reduce(S,B)[1];C=ChartGram(S,B);U,R=C.reduce(S,B);assert len(U.terms)==2 and full(S)==full(U);checks+=729
    # Shared Gram must reject changed literal chart, not changed amplitude.
    try:C.leakage(U,B)
    except Refusal:pass
    else:raise AssertionError('stale chart')
    # Same chart but exact changed leakage (safe vs leaked active vectors).
    S=State(2,(0,),[(Term(1),{(0,1):Q(1)})],B);C=ChartGram(S,B);assert C.leakage(S,B)=={0:0}
    T=State(2,(0,),[(Term(1),{(2,2):Q(1)})],B);assert C.leakage(T,B)[0]>0
    assert C.close(T,B)[2]==() and C.close(S,B)[2]==(0,)
    # Deep source-local reduction: no Gram acquired before admission.
    S=fixture();X=Budget();C=ChartGram(S,X);U,V,decision=select(S,X,Demand(leakage=5),probe_cap=10000,C=C)
    assert decision[0]=='local' and len(U.terms)==2 and C._H is None and V._H is None
    old=Budget();new=Budget();A=ChartGram(S,old)
    for _ in range(5):assert A.leakage(S,old)==V.leakage(U,new)
    assert work(X)+work(new)<work(old)
    print('depth62 local:',decision,'paid',work(X),'five shared leakage baseline/reduced',work(old),work(new),'including admission',work(X)+work(new),flush=True)
    # Reuse acquired Gram across leakage + rank + leakage, compare original two acquisitions.
    old=Budget();pair_leakage(S,old);oldU,_=reduce(S,old)
    new=Budget();C=ChartGram(S,new);masses=C.leakage(S,new);U,R=C.reduce(S,new)
    assert masses==pair_leakage(S,B) and len(U.terms)==len(oldU.terms)==2
    assert new.paid['rank_overlap']==6*31**3
    print('combined leakage+rank old/new logical',work(old),work(new),'overlap acquisitions 12 -> 6',flush=True)
    # Matched actual root-ticket routes, not an estimate used as acceptance.
    o=Budget();u=Budget();assert matched_route(S,U,o,u)==125
    lo,hi=bounds(S,C,Demand(observations=1));assert lo<=work(o)<=hi
    Ulocal,_=local_reduce(S,B);V=ChartGram(Ulocal,B);lo,hi=bounds(Ulocal,V,Demand(observations=1));z=Budget();assert matched_route(S,Ulocal,B,z)==125;assert lo<=work(z)<=hi
    print('matched depth62 physical route; logical original/factor/local',work(o),work(u),work(z),flush=True)
    # Zero probe and finite cap preserve the original state.
    for cap in (0,100):
        X=Budget();U,V,d=select(S,X,Demand(observations=1),probe_cap=cap);assert U is S and d[0]=='bypass' and d[1]<=cap
    # Baseline reservation survives a partially paid optional probe.
    Z=Budget();C0=ChartGram(S,Z);_,reserve=bounds(S,C0,Demand(leakage=1))
    X=Budget(reserve+100);U,V,d=select(S,X,Demand(leakage=1),probe_cap=10000)
    assert U is S and d[0]=='bypass' and X.left>=reserve
    assert V.leakage(U,X)==pair_leakage(S,B)
    # Many genuinely distinct outside functions, all depending on only
    # eight declared logical bits of the depth62 source. No fine enumeration.
    r=30;m=31;ts=[(Term(r),{(2,2):Q(1)})]
    for j in range(8):
        ts.extend([(Term(r,(),1<<j),{(0,1):Q(j+1)}),(Term(r,[(1<<j,0)]),{(1,0):Q(j+2)}),(Term(r,[(1<<j,1)]),{(2,2):Q(j-2)})])
    T=State(m,(0,),ts,B);C=ChartGram(T,B);H=C.matrix(T,B);X=Budget();Y=Budget()
    R0=_plan(T,H,X);R1=factor_plan(T,H,Y);assert len(R0.basis)==len(R1.basis)==9
    U=_replay(T,R1,H,B,256);assert len(U.terms)<=9
    for x in range(1<<8):
        for e in product(range(3),repeat=2):
            assert sum(t.value(x)*v.get(e,0) for t,v in T.terms)==sum(t.value(x)*v.get(e,0) for t,v in U.terms);checks+=1
    print('depth62 many-key factor:',len(T.terms),'->',len(U.terms),'terms; old/new factor logical',work(X),work(Y),flush=True)
    # High-rank source: a shared factorization avoids repeated prefix solves.
    T=State(31,(0,),[(Term(30,(),j),{(0,1):Q(j+1)}) for j in range(24)],B)
    H=ChartGram(T,B).matrix(T,B);X=Budget();Y=Budget()
    R0=_plan(T,H,X);R1=factor_plan(T,H,Y);assert len(R0.basis)==len(R1.basis)==24
    assert R0==R1 and work(Y)<work(X)
    print('depth62 independent factor:',len(T.terms),'terms; old/new factor logical',work(X),work(Y),flush=True)
    # Already acquired chart: general factor selection needs sufficient reuse.
    m=9;r=m-1;S=State(m,(0,),[(Term(r),{(2,2):Q(1)}),(Term(r,(),1),{(0,1):Q(1)}),(Term(r,[(1,0)]),{(1,0):Q(2)})],B)
    X=Budget();C=ChartGram(S,X);C.matrix(S,X)
    U,V,d=select(S,X,Demand(leakage=100),probe_cap=10000,C=C);assert d[0]=='factor' and len(U.terms)==2
    E=Budget();F=Budget();before=work(X)
    for _ in range(100):assert C.leakage(S,E)==V.leakage(U,F)
    assert work(E)==d[2] and work(F)==d[4] and d[1]+d[5]+work(F)<work(E)
    print('general factor selection',d,'executed continuation original/reduced',work(E),work(F),flush=True)
    print('PASS',checks,'spectral comparisons;',ranks,'rank checks;',overlaps,'pair norms; shared chart invalidation; 250 matched depth62 mass reads',flush=True)
if __name__=='__main__':main()
