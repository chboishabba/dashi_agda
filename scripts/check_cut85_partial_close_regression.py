"""Independent literal spectral checks of partial closure, original Cut84 state."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random
from check_cut84_residual import State,Term,W,Refusal
from check_cut85_partial_close import pair_leakage,close_ready,route_gate

class Budget:
    def __init__(self,cap):self.left=cap
    def pay(self,tag,n):
        if n>self.left:raise Refusal(tag)
        self.left-=n

def value(S,e):
    a=tuple(e[2*j+i] for j in S.active for i in (0,1))
    p=[e[2*j:2*j+2] for j in S.outside]
    if any(q not in ((0,1),(1,0)) for q in p):return Q(0)
    x=sum(q[0]<<i for i,q in enumerate(p))
    return sum(t.value(x)*v.get(a,0) for t,v in S.terms)
def full(S):return {e:value(S,e) for e in product(range(3),repeat=2*S.m)}
def literal_masses(S,f):
    return {j:sum(w*w*prod(Q(W[b],6) for b in e) for e,w in f.items() if e[2*j:2*j+2] not in ((0,1),(1,0))) for j in S.active}

def main():
    rng=Random(85);B=Budget(10**9);checks=certs=closed_count=0
    for m in (1,2,3):
        for _ in range(24):
            A=tuple(rng.sample(range(m),rng.randrange(1,m+1)));r=m-len(A)
            safe=set(rng.sample(range(len(A)),rng.randrange(len(A)+1)))
            es=[e for e in product(range(3),repeat=2*len(A)) if all(e[2*i:2*i+2] in ((0,1),(1,0)) for i in safe)]
            ts=[(Term(r,[(rng.randrange(1<<r),rng.randrange(2)) for i in range(rng.randrange(r+1))],rng.randrange(1<<r),Q(rng.randrange(-2,3),3)),{e:Q(rng.randrange(-2,3),5) for e in es}) for _ in range(2)]
            S=State(m,A,ts,B);f=full(S);want=literal_masses(S,f)
            T,masses,closed=close_ready(S,B);assert masses==want;certs+=len(A)
            assert set(closed)=={j for j,z in want.items() if not z};closed_count+=len(closed)
            assert full(T)==f;checks+=len(f)
            for j in reversed(closed):T=T.open(j,B,max_active=m)
            assert full(T)==f;checks+=len(f)
    # Cross-key cancellation must permit exactly one pair to reclose.
    # Pair 2 remains genuinely leaked; pair 0 has identical offcode
    # coefficients on the full outside support and opposite on siblings.
    v={(2,2,2,0):Q(1),(0,1,2,0):Q(2)};w={(2,2,2,0):Q(-1)}
    S=State(3,(0,2),[(Term(1),v),(Term(1,[(1,0)]),w),(Term(1,[(1,1)]),w)],B)
    T,masses,closed=close_ready(S,B);assert closed==(0,) and masses[0]==0 and masses[2]>0
    assert full(S)==full(T);checks+=3**6
    # Real physical permutation: swap physical vertices 0 and 4.
    P=tuple(tuple(Q(j==(4 if i==0 else 0 if i==4 else i)) for j in range(9)) for i in range(9))
    # Depth 62: keep one leaking pair while a second pair becomes safe.
    m=31;ts=[Term(m,[(3,0)],4,Q(2,3))];S=State.start(m,ts,B)
    S,_,_=route_gate(S,[0],P,B,max_active=2);assert S.active==(0,)
    S,_,_=route_gate(S,[3],P,B,max_active=2);assert S.active==(0,3)
    S,_,_=route_gate(S,[3],P,B,max_active=2);assert S.active==(0,)
    S,_,_=route_gate(S,[0],P,B,max_active=2);assert S.active==() and len(S.terms)==1
    t,v=S.terms[0];assert t.rows==ts[0].rows and t.phase==ts[0].phase and v[()]==ts[0].c
    # Pre-opening guard: one real leaked pair plus one safely opened pair
    # exhaust the active cap. A third requested pair is admitted only
    # after the safe pair is certified and returned to the outside chart.
    S=State.start(m,ts,B).gate([0],P,B).open(2,B)
    assert S.active==(0,2)
    U,_,_=route_gate(S,[3],P,B,max_active=2)
    assert 2 not in U.active and 0 in U.active
    U,_,_=route_gate(U,[3],P,B,max_active=2)
    U,_,_=route_gate(U,[0],P,B,max_active=2)
    assert not U.active and len(U.terms)==1
    t,v=U.terms[0];assert (t.rows,t.phase,v[()])==(ts[0].rows,ts[0].phase,ts[0].c)
    # Match the unchanged original physical observer before/after
    # partial reclosure. Original pair coordinates are interleaved.
    from check_cut84_residual import ResidualObserver
    from check_cut73_root_ticket import walk
    S=State.start(m,ts,B).gate([0],P,B).gate([3],P,B).gate([3],P,B)
    U,_,closed=close_ready(S,B);assert closed==(3,) and U.active==(0,)
    groups=tuple((i,i+m) for i in range(m))
    A=ResidualObserver(S,groups,B);C=ResidualObserver(U,groups,B)
    def read(p):
        a,c=A.read(p),C.read(p);assert Q(a,A.scale)==Q(c,C.scale);return a
    def advance(x):A.advance(x);C.advance(x)
    N=read(());assert N>0
    walk(2*m,N,N//2,read,advance);assert A.reads==C.reads==125
    print('matched original physical observer:',A.reads,'reads; active modes',9**len(S.active),'->',9**len(U.active),'; retained terms',len(S.terms),'->',len(U.terms),flush=True)
    # A genuinely over-cap active residual must still refuse.
    S=State.start(m,ts,B).gate([0],P,B).gate([3],P,B)
    assert all(pair_leakage(S,B).values())
    try:route_gate(S,[4],P,B,max_active=2)
    except Refusal:pass
    else:raise AssertionError('unsafe active cap')
    try:close_ready(T,Budget(0))
    except Refusal:pass
    else:raise AssertionError('budget')
    print('PASS',checks,'literal spectral comparisons;',certs,'pair norm comparisons;',closed_count,'certified closures; cross-key partial closure; depth62 real physical gate/inverse lifecycle',flush=True)
if __name__=='__main__':main()
