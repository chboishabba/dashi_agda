"""Independent exact spectral and original physical observer controls."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from dataclasses import replace
from sympy import Matrix
from check_cut84_residual import State,Term,Refusal,ResidualObserver
from check_cut85_partial_close import pair_leakage,close_ready
from check_cut85_partial_close_regression import full
from check_cut73_root_ticket import walk
from check_cut86_coherent_rank import reduce,replay,key

class Budget:
    def __init__(self,cap=10**9):self.left=cap;self.paid={}
    def pay(self,tag,n):
        if n>self.left:raise Refusal(tag)
        self.left-=n;self.paid[tag]=self.paid.get(tag,0)+n

def main():
    rng=Random(86);B=Budget();checks=ranks=0
    for m in (1,2,3):
        for _ in range(20):
            A=tuple(rng.sample(range(m),rng.randrange(m+1)));r=m-len(A)
            es=list(product(range(3),repeat=2*len(A)))
            ts=[(Term(r,[(rng.randrange(1<<r),rng.randrange(2)) for j in range(rng.randrange(r+1))],rng.randrange(1<<r),Q(rng.randrange(-2,3),3)),{e:Q(rng.randrange(-2,3),5) for e in es}) for _ in range(5)]
            S=State(m,A,ts,B);U,R=reduce(S,B)
            n=len(S.terms)
            assert len(R.basis)==(Matrix([[t.value(x) for t,v in S.terms] for x in range(1<<r)]).rank() if n else 0);ranks+=1
            assert full(S)==full(U);checks+=3**(2*m)
            assert pair_leakage(S,B)==pair_leakage(U,B)
            # Same chart, changed active vector, literal replay.
            T=State(m,A,[(t,{e:2*w for e,w in v.items()}) for t,v in S.terms],B)
            assert key(T)==R.source
            assert full(replay(T,R,B))==full(T);checks+=3**(2*m)
    # Three distinct nonparallel function keys, exact relation 1=I0+I1.
    m=31;r=m-1;A=(0,);v={(0,1):Q(2),(2,2):Q(1)};w={(1,0):Q(3),(2,2):Q(-1)}
    S=State(m,A,[(Term(r),v),(Term(r,[(1,0)]),w),(Term(r,[(1,1)]),{(0,1):Q(1),(2,2):Q(2)})],B)
    rank_budget=Budget();U,R=reduce(S,rank_budget);assert len(S.terms)==3 and len(U.terms)==len(R.basis)==2
    assert pair_leakage(S,B)==pair_leakage(U,B)
    # Checked replay must reject a forged coefficient and a changed chart.
    c=list(R.columns);c[-1]=(c[-1][0]+1,c[-1][1]);bad=replace(R,columns=tuple(c))
    float_col=list(R.columns);float_col[0]=tuple(float(x) for x in float_col[0])
    for T,receipt in [(S,bad),(U,R),(S,replace(R,columns=tuple(float_col)))]:
        try:replay(T,receipt,B)
        except Refusal:pass
        else:raise AssertionError('invalid receipt')
    # Source equality checked with original consumer on physical interleaving.
    groups=tuple((i,i+m) for i in range(m));B0=Budget();B1=Budget();A0=ResidualObserver(S,groups,B0);A1=ResidualObserver(U,groups,B1)
    def read(p):
        a,b=A0.read(p),A1.read(p);assert Q(a,A0.scale)==Q(b,A1.scale);return a
    def advance(x):A0.advance(x);A1.advance(x)
    N=read(());walk(2*m,N,N//2,read,advance);assert A0.reads==A1.reads==125
    print("depth62 rank acquisition+transfer",sum(rank_budget.paid.values()),"logical units; observer probes",A0.work,"->",A1.work,"; observer logical units",sum(B0.paid.values()),"->",sum(B1.paid.values()),flush=True)
    # Same future physical gate; all small spectral
    # entries checked, including subsequent partial closure.
    r=2;m=3;S=State(m,(0,),[(Term(r),v),(Term(r,[(1,0)]),w),(Term(r,[(1,1)]),{(0,1):Q(1),(2,2):Q(2)})],B)
    U,_=reduce(S,B);P=tuple(tuple(Q(j==(4 if i==0 else 0 if i==4 else i)) for j in range(9)) for i in range(9))
    for j in (1,0,1):
        S=S.gate([j],P,B,max_active=2);U=U.gate([j],P,B,max_active=2)
        assert full(S)==full(U);checks+=3**6
        assert pair_leakage(S,B)==pair_leakage(U,B)
        S,_,_=close_ready(S,B);U,_,_=close_ready(U,B)
        assert full(S)==full(U);checks+=3**6
    # Exact cancellation of all active directions across different keys.
    T=State(2,(0,),[(Term(1),v),(Term(1,[(1,0)]),{e:-x for e,x in v.items()}),(Term(1,[(1,1)]),{e:-x for e,x in v.items()})],B)
    Z,R0=reduce(T,B);assert len(R0.basis)==2 and not Z.terms and not any(full(Z).values())
    try:reduce(T,Budget(0))
    except Refusal:pass
    else:raise AssertionError('budget')
    print('PASS',checks,'spectral comparisons;',ranks,'independent ranks; 125 matched depth62 physical masses; receipt refusals, future gates, zero-field control',flush=True)
    print('logical paid',B.paid,flush=True)
if __name__=='__main__':main()
