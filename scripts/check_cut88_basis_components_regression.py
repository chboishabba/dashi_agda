"""Independent literal rank, component and matched continuation controls."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from sympy import Matrix
from check_cut84_residual import State,Term,Refusal,ResidualObserver
from check_cut85_partial_close_regression import full
from check_cut86_coherent_rank import _plan,_replay
from check_cut86_coherent_rank_regression import Budget
from check_cut87_shared_gram import ChartGram,factor_plan,Demand
from check_cut87_shared_gram_regression import fixture,work
from check_cut88_basis_components import bordered,select_basis,components,ComponentObserver,select_component_observer
from check_cut73_root_ticket import walk


def match(S,U,B0,B1):
    m=S.m;groups=tuple((i,i+m) for i in range(m));A=ResidualObserver(S,groups,B0);C=U(groups,B1)
    def read(p):
        a,c=A.read(p),C.read(p);assert Q(a,A.scale)==Q(c,C.scale);return a
    def advance(x):A.advance(x);C.advance(x)
    N=read(())
    if N:walk(2*m,N,N//2,read,advance)
    assert A.reads==C.reads
    return A.reads


def main():
    rng=Random(88);B=Budget();checks=ranks=reads=0
    for m in (1,2,3):
        for _ in range(20):
            A=tuple(rng.sample(range(m),rng.randrange(m+1)));r=m-len(A);es=list(product(range(3),repeat=2*len(A)))
            ts=[(Term(r,[(rng.randrange(1<<r),rng.randrange(2)) for j in range(rng.randrange(r+1))],rng.randrange(1<<r),Q(rng.randrange(-2,3),3)),{e:Q(rng.randrange(-2,3),5) for e in es}) for _ in range(5)]
            S=State(m,A,ts,B);H=ChartGram(S,B).matrix(S,B);n=len(H)
            rank=Matrix([[t.value(x) for t,v in S.terms] for x in range(1<<r)]).rank() if n else 0
            for order in (tuple(range(n)),tuple(reversed(range(n)))):
                R=bordered(S,H,B,order);assert len(R.basis)==rank;ranks+=1
                U=_replay(S,R,H,B,256);assert full(S)==full(U);checks+=3**(2*m)
            reads+=match(S,lambda groups,M:ComponentObserver(S,groups,M),B,B)
    print('small',checks,'spectral',ranks,'rank',reads,'mass reads',flush=True)
    for mode in ('independent','dependent'):
        r=30;m=31;ts=[(Term(r,(),j),{(0,1):Q(j+1)}) for j in range(24)] if mode=='independent' else [(Term(r),{(2,2):Q(1)})]+[(Term(r,rows,p),{(0,1):Q(j+1)}) for j in range(8) for rows,p in (((),1<<j),(((1<<j,0),),0),(((1<<j,1),),0))]
        S=State(m,(0,),ts,B);H=ChartGram(S,B).matrix(S,B);X=Budget();Y=Budget();Z=Budget();a=_plan(S,H,X);b=factor_plan(S,H,Y);c=bordered(S,H,Z);assert a==b==c
        print(mode,len(S.terms),'rank',len(c.basis),'incremental/shared/bordered',work(X),work(Y),work(Z),flush=True)
    S=fixture();X=Budget();U,C,d=select_basis(S,X,Demand(leakage=5),10000);assert d[0]=='local';assert len(U.terms)==2
    S=State(9,(0,),[(Term(8),{(2,2):Q(1)}),(Term(8,(),1),{(0,1):Q(1)}),(Term(8,[(1,0)]),{(1,0):Q(2)})],B)
    X=Budget();C=ChartGram(S,X);C.matrix(S,X);U,V,d=select_basis(S,X,Demand(leakage=1000),10000,C=C);assert d[0]=='bordered';assert len(U.terms)==2
    Y=Budget();Z=Budget()
    for _ in range(1000):assert C.leakage(S,Y)==V.leakage(U,Z)
    assert d[1]+work(Z)<work(Y);print('admitted basis',d,work(Y),work(Z),flush=True)
    X=Budget();U,V,d=select_basis(S,X,Demand(observations=1),0);assert U is S and d[0]=='bypass'
    m=31;r=m-2;J=(4,0);a={(0,1):Q(2),(2,2):Q(-1)};b={(1,0):Q(3),(0,2):Q(1)}
    def tensor(a,b):return {x+y:u*v for x,u in a.items() for y,v in b.items()}
    S=State(m,J,[(Term(r),tensor(a,b)),(Term(r,[(1,0)],2),tensor(b,a))],B)
    X=Budget();Y=Budget();assert components(S,B)[0]==((4,),(0,))
    assert match(S,lambda groups,M:ComponentObserver(S,groups,M),X,Y)==125
    print('depth62 component original/new total',work(X),work(Y),'inverse',X.paid['active_inverse'],Y.paid['active_inverse'],flush=True)
    X=Budget();Y=Budget();decision=[]
    def chosen(groups,M):
        O,d=select_component_observer(S,groups,M,10000);decision.append(d);return O
    assert match(S,chosen,X,Y)==125 and decision[0][0]=='components' and work(Y)<work(X)
    print('charged component selection',decision[0],work(X),work(Y),flush=True)
    T=State(3,(2,0),[(Term(1),{(0,1,0,1):Q(1),(1,0,1,0):Q(-2)})],B);assert components(T,B)[0]==((2,0),)
    assert match(T,lambda groups,M:ComponentObserver(T,groups,M),B,B)==13
    X=Budget();O,d=select_component_observer(T,tuple((i,i+3) for i in range(3)),X,10000);assert d[0]=='bypass'
    try:components(S,Budget(0))
    except Refusal:pass
    else:raise AssertionError('budget')
    print('PASS',flush=True)
if __name__=='__main__':main()
