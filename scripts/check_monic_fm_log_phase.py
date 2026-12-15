"""Integral logarithmic phase and depth-three precision for the original FM fibre.
DASHI antipodal 369 hierarchy, RecursiveFibreTower, Paper 11; classical Stirling
change of basis. No ternary/5-adic ring identification.
"""
from functools import lru_cache
from itertools import product
from math import prod
from check_monic_fm_bar import add, scale
from check_monic_fm_fibres import diff, shapes, Mixed, nondegenerate
from check_monic_fm_grade_pushforward import GradeMixed, Cancel, rootgrade
from check_monic_fm_pullback import Pullback, MixedPullback

@lru_cache(None)
def stir(n,j,signed):
    if n==0:return int(j==0)
    if j<1 or j>n:return 0
    return stir(n-1,j-1,signed)+(-(n-1) if signed else j)*stir(n-1,j,signed)

def digits(x,n):
    out=[]
    for _ in range(n):
        d=(x+2)%5-2;out.append(d);x=(x-d)//5
    return tuple(out)

def phase_order(O,k):
    I,e,a=k[2];t=len(O.m)
    return a[t]+int(t in I)

def make(O,g,M):
    if any(m!=M for m in O.m) or any(any(any(e) for e in u) for u in O.u):
        raise ValueError('requires independent constant monic roots')
    if O.J>6 or O.w!=2:raise ValueError('phase-tail envelope here is J<=6,w=2')
    n=0;t=M
    while t>1 and t%5==0:n+=1;t//=5
    assert t==1
    P=Pullback(O,phase_pin=True)
    def paired(k):
        return phase_order(O,k)>=3 or (sum(k[2][2])+len(k[2][0])>=O.w and any(rootgrade(g,k,M,O.r,O.V,O.v)))
    return Cancel(lambda j,F:diff(O,g,F),lambda j,F:P.dstar(g,j,F),paired,5**O.N,n+O.N)

class PhaseMixed(GradeMixed):
    """Reuse the original witness, source-charge and separator replay unchanged."""
    def __init__(self,X):
        super().__init__(X)
        self.old=MixedPullback(X,phase_pin=True)
        self.S=make(X.S,X.G,X.M);self.T=make(X.T,X.h,X.M)

def ranks(O,g,d,M):
    raw=old=new=0;b=len(O.m)
    for n,s,I,a in shapes(O,g,d):
        A=O.chart(g,n)
        count=prod(m-1 if j>b and j not in I and not a[j] else m for j,m in enumerate(A.m))
        raw+=count
        count=count//M**b if sum(a)+len(I)>=O.w else count
        old+=count
        if a[b]+int(b in I)<3:new+=count
    return raw,old,new

def logbasis(A,t,j):
    out={}
    for n in range(j,A.J):out=add(out,A.gamma(t,n),stir(n,j,True))
    return A.clean(out)

def phase_check():
    counts=dict(digits=0,stirling=0,log=0,tail=0,project=0,rows=0,mark=0)
    for n in range(1,5):
        for x in range(5**n):
            a=digits(x,n);assert sum(v*5**i for i,v in enumerate(a))%5**n==x
            assert digits(-x,n)==tuple(-v for v in a)
            assert digits(5*x,n)==(0,)+a[:-1];counts['digits']+=3
    for n,j in product(range(12),repeat=2):
        assert sum(stir(n,k,True)*stir(k,j,False) for k in range(12))==int(n==j)
        counts['stirling']+=1
    for M,G,h in ((5,5,5),(125,25,5)):
        X=Mixed(M,G,h);O=X.T;g=h;t=len(O.m);A=O.chart(g,0)
        for j in range(A.J):
            L=logbasis(A,t,j)
            assert A.clean(A.phi(A.form(L)),A.out)==A.clean(scale(A.form(L),5**j),A.out)
            if j>=2:assert A.clean(A.phi(A.form(L),2),A.out)==A.clean(scale(A.form(L),5**(j-2)),A.out)
            counts['log']+=1
        for n in range(3):
            A=O.chart(g,n)
            for j,form in ((3,()),(2,(t,)),(4,()),(5,())):
                if j+len(form)>=A.J:continue
                key=(form,A.z,A.unitvec(t,j))
                assert all(phase_order(O,(nn,s,l))>=3 for nn,s,l in O.total_column(g,n,0,key));counts['tail']+=1
                assert all(v%5==0 for v in A.phi({key:1},2).values());counts['tail']+=1
                if n:
                    for i in range(n+1):
                        assert all(phase_order(O,(n-1,0,l))>=3 for l in O.face(g,n,i).apply({key:1}));counts['tail']+=1
                assert all(phase_order(O,(n,0,l))>=3 for l in O.precision(G,h,n).apply({key:1}));counts['tail']+=1
        C=make(O,g,M);A=O.chart(g,0)
        for j in range(3,A.J):
            F={(0,1,((),A.z,A.unitvec(t,j))):1}
            assert not C.project(1,F)
            assert C.clean(add(diff(O,g,C.H(1,F)),C.H(2,diff(O,g,F))))==F;counts['project']+=2
        if M==5:
            Y=PhaseMixed(X)
            for owner,C,O0,g0,d in [('x',Y.S,X.S,G,1),('u',Y.T,X.T,h,0)]:
                for n,s,I,a in list(shapes(O0,g0,d))[:5]:
                    A0=O0.chart(g0,n);k=(n,s,(I,A0.z,a))
                    if C.ispair(k) or not nondegenerate(O0,n,k[2]):continue
                    for row,v in list(Y.column(owner,k).items())[:1]:
                        assert Y.row(row).get((owner,k),0)%M==v%M;counts['rows']+=1
        else:
            Y=PhaseMixed(X);mark=X.H.primitive_candidate(h,32)
            assert not diff(X.H,h,mark)
            R=Y.rhs(mark);assert R;counts['mark']+=1
            print('diagnostic mark',len(mark),'old',len(GradeMixed(X).rhs(mark)),'new',len(R),flush=True)
            print('source ranks',ranks(X.S,G,1,M),'target ranks',ranks(X.T,h,1,M),flush=True)
    print('PASS',counts,'total',sum(counts.values()),flush=True)


# Signed phase exponent transport: T**a gamma_j(L) (dlog T)**eps.
# Coefficients are integral; negative exponents only occur for the unit T.
def balanced_carry(a,g):
    b=(a+g//2)%g-g//2
    return b,(a-b)//g

def phase_push(a,j,eps,g,h,k,J):
    """T->T^k, L_g->(kg/h)L_h, dlog T->k dlog T.
    Return target balanced exponent, log degree and coefficient; no p division.
    Precision uses k=1; Frobenius uses h=g,k=5.
    """
    from math import comb
    if k*g%h:raise ValueError('nonintegral logarithmic scaling')
    b,q=balanced_carry(k*a,h)
    return {(b,j+r,eps):(k*g//h)**j*k**eps*q**r*comb(j+r,j)
            for r in range(J-j-eps) if r==0 or q}

def phase_materialize(A,t,F):
    from math import comb
    g=A.m[t];R={}
    for (a,j,eps),c in F.items():
        b=a%g;q=(a-b)//g;P={}
        for r in range(A.J-j-eps):
            P=add(P,logbasis(A,t,j+r),q**r*comb(j+r,j))
        P=A.mul(P,A.mon(A.unitvec(t,b)))
        if eps:
            # T^-1 dT; reduce its inverse using the finite phase logarithm.
            Q={}
            for r in range(A.J):Q=add(Q,logbasis(A,t,r),(-1)**r)
            P=A.mul(P,A.mul(Q,A.mon(A.unitvec(t,g-1))))
        R=add(R,A.form(P,(t,) if eps else ()),c)
    return A.clean(R,A.out)

def signed_check():
    from check_monic_fm_bar import PD
    checks=0
    for g in (5,25,125):
        for a in range(-g//2+1,g//2+1):
            b,q=balanced_carry(5*a,g)
            assert q in range(-2,3) and q==digits(a, {5:1,25:2,125:3}[g])[-1]
            assert balanced_carry(-5*a,g)==(-b,-q);checks+=2
        A=PD((g,),({(0,):1},),3);J=A.J
        for a,j,eps in product((-g//2+1,-1,0,1,g//2),(0,1,2),(0,1)):
            F={(a,j,eps):1};P=phase_materialize(A,0,F)
            assert A.clean(A.phi(P),A.out)==phase_materialize(A,0,phase_push(a,j,eps,g,g,5,J));checks+=1
            assert phase_push(-a,j,eps,g,g,5,J)=={(-b,r,e):c*(-1)**(r-j) for (b,r,e),c in phase_push(a,j,eps,g,g,5,J).items()};checks+=1
        if g>5:
            from check_monic_fm_bar import Map
            h=g//5;B=PD((h,),({(0,):1},),3)
            C={}
            for i in range(5):C=add(C,B.mon((h*i,)))
            R=Map(A,B,[(1,)],[(0,B.clean(C))])
            for a,j,e in product((-g//2+1,0,g//2),(0,1,2),(0,1)):
                assert B.clean(R.apply(phase_materialize(A,0,{(a,j,e):1})),B.out)==phase_materialize(B,0,phase_push(a,j,e,g,h,1,J));checks+=1
    print('PASS',checks,'signed phase carry, Frobenius and restriction controls',flush=True)


def phase_pull(b,r,eps,g,h,k,J,mod=None):
    """Exact five-child inverse for one Frobenius or precision edge."""
    from math import comb
    if not 0<=r+eps<J:return {}
    if k==5 and h==g:
        if b%5:return {}
        centre,step=b//5,g//5
    elif k==1 and g==5*h:centre,step=b,h
    else:raise ValueError('not a single five-adic edge')
    out={}
    for q in range(-2,3):
        a=centre+q*step
        assert balanced_carry(k*a,h)==(b,q)
        for j in range(r+1):
            c=(k*g//h)**j*k**eps*q**(r-j)*comb(r,j)
            if mod is not None:c%=mod
            if c:out[(a,j,eps)]=c
    return out


def pull_check():
    from collections import defaultdict
    from sympy import symbols, cancel
    checks=0
    for g in (5,25,125):
        for h,k in ((g,5),(g//5,1)):
            for m in (5,25,125):
                rows=defaultdict(dict)
                for a,j,e in product(range(-g//2+1,g//2+1),range(6),(0,1)):
                    for b,c in phase_push(a,j,e,g,h,k,6).items():
                        if c%m:rows[b][(a,j,e)]=c%m
                for b,r,e in product(range(-h//2+1,h//2+1),range(6),(0,1)):
                    assert phase_pull(b,r,e,g,h,k,6,m)==rows[b,r,e];checks+=1
    # The actual bar-reversal maps preserve the defining relation ideal.
    # Exact rational substitutions prove both face identities and Frobenius
    # compatibility on generators, hence on the induced PD maps.
    Z,T=symbols('Z T',nonzero=True)
    for g in (5,25,125):
        assert cancel(T**(-g)-1+(T**g-1)/T**g)==0;checks+=1
        for n in (0,1,2):
            X=symbols('X1:'+str(n+1));vars=(T,)+X
            tau={T:1/T}|{x:X[n-1-i]/T for i,x in enumerate(X)}
            for x in vars:
                assert cancel(tau[x].subs(tau,simultaneous=True)-x)==0;checks+=1
                phi={v:v**5 for v in vars}
                assert cancel(tau[x].subs(phi,simultaneous=True)-phi[x].subs(tau,simultaneous=True))==0;checks+=1
            for i,x in enumerate(X):
                y=X[n-1-i];assert cancel(tau[x]**g-Z**g-((y**g-Z**g)-Z**g*(T**g-1))/T**g)==0;checks+=1
            if n:
                Y=X[:-1];tau0={T:1/T}|{x:Y[len(Y)-1-i]/T for i,x in enumerate(Y)}
                def face(i):
                    d={T:T}
                    for j,x in enumerate(X):
                        if i==0 and j==0:d[x]=Z
                        elif i==n and j==n-1:d[x]=Z*T
                        else:d[x]=Y[j-int(j>=i)]
                    return d
                for i in range(n+1):
                    for x in vars:
                        assert cancel(tau[x].subs(face(i),simultaneous=True)-face(n-i)[x].subs(tau0,simultaneous=True))==0;checks+=1
    print('PASS',checks,'complete phase inverse rows and bar-reversal generator identities',flush=True)

if __name__=='__main__':
    phase_check();signed_check();pull_check()
