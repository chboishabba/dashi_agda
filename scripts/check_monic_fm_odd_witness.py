"""Original bar reversal and mixed-precision odd witness transport.
DASHI antipodal-five; original FM producer and retained cutoff homotopy.
No assertion of strict equivariance of the chosen contracted complement.
"""
from functools import lru_cache
from math import factorial
from check_monic_fm_bar import add, scale
from check_monic_fm_fibres import clean, diff, lift, restrict, tail_H, grade

@lru_cache(maxsize=32)
def reversal_data(O,g,n):
    A=O.chart(g,n);t=len(O.m)
    Q={}
    for j in range(A.J):Q=add(Q,A.gamma(t,j),(-1)**j*factorial(j))
    Q=A.clean(Q) # T^-g
    Tin=A.mul(A.mon(A.unitvec(t,g-1)),Q)
    if A.mul(A.var(t),Tin)!=A.one():raise ArithmeticError('phase inverse')
    X=[A.var(i) for i in range(t)]+[Tin]
    X += [A.mul(A.var(t+n+1-i),Tin) for i in range(1,n+1)]
    Zg=A.mon(tuple(g*x for x in O.Z(A)))
    minusZg=scale(Zg,-1)
    dX=[A.d(A.form(x)) for x in X]
    return A,t,Q,tuple(X),minusZg,tuple(dX)

@lru_cache(maxsize=4096)
def gamma_image(O,g,n,i,j):
    A,t,Q,X,minusZg,dX=reversal_data(O,g,n)
    if i<t:return A.gamma(i,j)
    if i==t:return A.mul(A.pow(scale(Q,-1),j),A.gamma(t,j))
    rev=2*t+n+1-i
    R={}
    for k in range(j+1):
        R=add(R,A.mul(A.pow(minusZg,k),A.mul(A.gamma(rev,j-k),A.gamma(t,k))))
    return A.mul(A.pow(Q,j),R)

@lru_cache(maxsize=2048)
def reverse_column(O,g,n,key):
    A,t,Q,X,minusZg,dX=reversal_data(O,g,n)
    I,e,a=key;P=A.one()
    for i,k in enumerate(e):
        if k:P=A.mul(P,A.pow(X[i],k))
    for i,k in enumerate(a):
        if k:P=A.mul(P,gamma_image(O,g,n,i,k))
    F=A.form(P)
    for i in I:
        R={}
        for (K,u,b),v in F.items():
            for (J,w,c),z in dX[i].items():
                j=J[0]
                if j in K:continue
                sign=(-1)**sum(k>j for k in K)
                R=add(R,A.form(A.mul({(u,b):v},{(w,c):z}),tuple(sorted(K+J))),sign)
        F=A.clean(R)
    return A.clean(scale(F,(-1)**(n*(n+1)//2)),A.out)

def reverse(O,g,F):
    R={}
    for (n,s,k),v in F.items():
        R=add(R,{(n,s,l):c for l,c in reverse_column(O,g,n,k).items()},v)
    return clean(O,R)

def odd_original_witness(X,mark,witness):
    # Verify oddness on the original high-cutoff mark at coefficient h.
    if clean(X.H,add(reverse(X.H,X.h,mark),mark)):
        raise ValueError('original mark is not odd')
    x=clean(X.S,{k:v for (o,k),v in witness.items() if o=='x'})
    u=clean(X.T,{k:v for (o,k),v in witness.items() if o=='u'})
    if diff(X.S,X.G,x):raise ArithmeticError('source witness is not closed')
    tx=reverse(X.S,X.G,x)
    # Defect of the chosen lift lives in the cutoff tail. For a cycle
    # A= tau_H lift(x)-lift(tau_S x), d H_tail A = A.
    A=clean(X.H,add(reverse(X.H,X.G,lift(X.S,X.H,X.G,x)),
                    lift(X.S,X.H,X.G,tx),-1))
    if any(grade(k)<X.S.J for n,s,k in A):
        raise ArithmeticError('reversal-lift defect escaped cutoff tail')
    H=tail_H(X.H,A,X.S.J)
    if diff(X.H,X.G,H)!=A:raise ArithmeticError('cutoff reversal charge')
    charge=restrict(X.H,X.G,X.h,H)
    ox=clean(X.S,scale(add(x,tx,-1),pow(2,-1,X.h)))
    ou=clean(X.T,scale(add(add(u,reverse(X.T,X.h,u),-1),charge,-X.c),pow(2,-1,X.M)))
    if clean(X.S,add(reverse(X.S,X.G,ox),ox)):
        raise ArithmeticError('projected source not odd')
    result={('x',k):v for k,v in ox.items()} | {('u',k):v for k,v in ou.items()}
    residual={(1,k):X.c*v for k,v in mark.items()}
    for (o,k),v in result.items():residual=add(residual,X.column(o,k),-v)
    if any(v%X.M for v in residual.values()):raise ArithmeticError('odd original replay failed')
    return result

def check():
    from check_monic_fm_fibres import chart,shapes,nondegenerate,Mixed
    checks=0
    O=chart(5,1);g=5
    for degree in (0,1):
        for n,s,I,a in list(shapes(O,g,degree)):
            A=O.chart(g,n)
            e=tuple(1 if m>1 else 0 for m in A.m)
            k=(I,e,a)
            if not nondegenerate(O,n,k):continue
            F={(n,s,k):1};T=reverse(O,g,F)
            assert reverse(O,g,T)==F
            assert reverse(O,g,diff(O,g,F))==diff(O,g,T)
            checks+=2
    X=Mixed(5,5,5)
    # Construct a literal odd boundary; zero source is allowed.
    A=X.T.chart(5,0);u={(0,0,((),A.z,(0,2))):1}
    # An odd candidate from a nonconstant phase exponent.
    u={(0,0,((),(0,1),(0,2))):1}
    u=clean(X.T,add(u,reverse(X.T,5,u),-1))
    mark=diff(X.T,5,u)
    assert mark
    out=odd_original_witness(X,mark,{('u',k):v for k,v in u.items()})
    assert out;checks+=1
    print('PASS',checks,'original reversal and odd witness checks')

if __name__=='__main__':check()
