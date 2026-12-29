"""TG165: exact contact algebra and numerical modular Wilson-style controls.
Finite-dimensional diagnostics, not continuous Wilson or kernel certificates.
"""
from fractions import Fraction as F
from random import Random
from itertools import product
import numpy as np
import sympy as sp
from scipy.linalg import eigh, expm
from scipy.special import ive
from scipy.integrate import quad

rng = Random(165)
exact = numerical = 0

def check(x):
    global exact
    assert x
    exact += 1

def diag(x):
    global numerical
    assert x
    numerical += 1

def near(a,b,tol=3e-8):
    return np.linalg.norm(np.asarray(a)-np.asarray(b)) <= tol*(1+np.linalg.norm(a)+np.linalg.norm(b))

# Exact arbitrary matrix trace contact algebra, including noncommuting marks.
def comm(a,b): return a*b-b*a
for trial in range(40):
    n=3
    A=sp.Matrix(n,n,lambda i,j:rng.randrange(-2,3))
    Q=A-A.T
    K=sp.Matrix(n,n,lambda i,j:rng.randrange(-2,3))
    H=sp.Matrix(n,n,lambda i,j:rng.randrange(-2,3))
    G=sp.Matrix(n,n,lambda i,j:rng.randrange(-2,3))
    for p,q in product(range(1,5),repeat=2):
        a,b=K**p,K**q
        lhs=sp.trace(H*comm(a,Q)*G*b+H*a*G*comm(b,Q))
        rhs=sp.trace(comm(Q,H)*a*G*b+H*a*comm(Q,G)*b)
        check(lhs==rhs)
        check(sp.trace(comm(K**(p+q),Q))==0)
    L=sp.diag(*[rng.randrange(0,4) for _ in range(n)])
    X=sp.Matrix(n,n,lambda i,j:rng.randrange(-3,4))
    R=A*A.T
    # Transfer the double commutator to the marked density, without a sign claim.
    check(sp.trace(X*X.T*comm(L,comm(L,R)))==sp.trace(R*comm(L,comm(L,X*X.T))))
    check(comm(L,comm(L,X*X.T))==comm(L,comm(L,X))*X.T+2*comm(L,X)*comm(L,X.T)+X*comm(L,comm(L,X.T)))

# Positive folded measure variance and fast tail: exact rational controls.
for _ in range(150):
    v=F(rng.randrange(1,8),10)
    y=[F(rng.randrange(1,10),10) for _ in range(8)]
    a=[F(rng.randrange(1,8),7) for _ in y]
    j=rng.randrange(2,10); J=rng.randrange(0,8)
    w=[(1+x**J)*x**j*z for x,z in zip(y,a)]
    D=sum(w); f=[(1-x)**2/x for x in y]
    r=sum(wi*fi for wi,fi in zip(w,f))/D
    var=sum(wi*(fi-r)**2 for wi,fi in zip(w,f))/D
    tail=2*v**(j-2)*sum(a)/D
    check(var<=(1-v)**2/v*r+tail)
    g=[F(rng.randrange(-5,6),3) for _ in w]
    cov=sum(wi*(fi-r)*gi for wi,fi,gi in zip(w,f,g))/D
    check(cov**2<=var*sum(wi*gi**2 for wi,gi in zip(w,g))/D)

z=sp.symbols('z')
f=z/(2*sp.tanh(z/2)); g=z/(2*sp.sinh(z/2))
check(sp.limit((f-1)/z**2,z,0)==sp.Rational(1,12))
check(sp.limit((1-g)/z**2,z,0)==sp.Rational(1,24))
check(sp.simplify(f-g*sp.cosh(z/2))==0)

def filters(w):
    f=np.ones_like(w); g=np.ones_like(w)
    m=np.full_like(w,1/12); e=np.full_like(w,1/24)
    ok=np.abs(w)>1e-4
    x=w[ok]/2
    f[ok]=x/np.tanh(x); g[ok]=x/np.sinh(x)
    m[ok]=(f[ok]-1)/w[ok]**2; e[ok]=(1-g[ok])/w[ok]**2
    y=w[~ok]
    f[~ok]=1+y*y/12-y**4/720
    g[~ok]=1-y*y/24+7*y**4/5760
    m[~ok]=1/12-y*y/720
    e[~ok]=1/24-7*y*y/5760
    return f,g,m,e

def ncomm(a,b): return a@b-b@a

def apply_matrix(beta,B,C,E,H):
    # B>=0, C positive contraction, E commuting with C; K=MCM.
    M=expm(-beta*B/2); K=M@C@M
    lam,V=eigh(K)
    diag(np.min(lam)>0)
    h=-np.log(lam); L=np.diag(h); k=np.diag(lam)
    B=V.T@B@V; H=V.T@H@V
    Croot=expm(0.5*matrixlog(C))
    U=Croot@M@V@np.diag(1/np.sqrt(lam))
    P=U.T@E@U
    diag(near(U.T@U,np.eye(len(lam))))
    delta=h[:,None]-h[None,:]
    f,g,m,e=filters(delta)
    S=beta*B-P; R=beta*m*B+e*P
    Q=delta*R
    dL=beta*f*B-g*P
    diag(near(dL,S+ncomm(L,Q)))
    diag(near(Q,-Q.T))
    diag(np.min(eigh(m,eigvals_only=True))>=-1e-9)
    diag(np.min(eigh(e,eigvals_only=True))>=-1e-9)
    diag(np.min(eigh(R,eigvals_only=True))>=-1e-9)
    diag(np.min(eigh(L-beta*B,eigvals_only=True))>=-1e-8)
    # E <= c A for these fixtures, so P <= c L.
    c=800*beta+1
    diag(np.min(eigh(c*L-P,eigvals_only=True))>=-1e-7)
    diag(np.min(eigh((1/12+c/24)*L-R,eigvals_only=True))>=-1e-7)
    dot=-beta/2*(B@k+k@B)+np.sqrt(lam[:,None]*lam[None,:])*P
    diag(near(dot,-np.sqrt(lam[:,None]*lam[None,:])*(dL/g)))
    def Kpow(n): return np.diag(lam**n)
    def der(n): return sum(Kpow(i)@dot@Kpow(n-1-i) for i in range(n))
    # Exact integrated logarithmic mean (no quadrature).
    def bulk(n):
        diff=delta*n
        factor=np.ones_like(delta)*n
        ok=np.abs(diff)>1e-6
        factor[ok]=2*np.sinh(diff[ok]/2)/delta[ok]
        factor[~ok]=n*(1+diff[~ok]**2/24)
        return -np.exp(-n*(h[:,None]+h[None,:])/2)*factor*S
    for n in (1,2,3,4,6):
        diag(near(der(n),bulk(n)+ncomm(Kpow(n),Q)))
    N=16
    Z=np.sum(lam**N); dz=np.trace(der(N)); dzb=np.trace(bulk(N))
    diag(near(dz,dzb))
    dH=ncomm(Q,H)
    vals=[]; derivs=[]; recomb=[]
    for t in (4,6,8,10,12):
        a,b=Kpow(t),Kpow(N-t)
        val=np.trace(H@a@H@b)/Z
        raw=np.trace(H@der(t)@H@b+H@a@H@der(N-t))/Z-val*dz/Z
        split=np.trace(H@bulk(t)@H@b+H@a@H@bulk(N-t)+dH@a@H@b+H@a@dH@b)/Z-val*dzb/Z
        diag(near(raw,split))
        vals.append(val); derivs.append(raw); recomb.append(split)
    dw=np.array([0,1,-2,1,0]); ew=np.array([1,-4,6,-4,1])
    D=dw@vals; E4=ew@vals
    diag(D>=-1e-12 and E4>=-1e-12)
    if D>1e-10:
        rr=E4/D
        deriv_ratio=(ew@derivs-rr*(dw@derivs))/D
        split_ratio=(ew@recomb-rr*(dw@recomb))/D
        diag(near(deriv_ratio,split_ratio,2e-5))
        # Actual BC5 D weights with b=2, equal outer pads u=v=2.
        W=(lam[:,None]**(2+1)*lam[None,:]**(2+1)*(lam[None,:]**2-lam[:,None]**2))**2/Z
        # t=8, N=16, u=v=2, b=2 -> BC5 width u+v+2b=8.
        d2=np.sum(W*H*H)
        diag(near(d2,D))
        ff=4*np.sinh(delta)**2
        diag(near(np.sum(W*H*H*ff),E4))
        # Use spectral D-variance for the contact part, all cross terms retained.
        rr2=np.sum(W*H*H*ff)/d2
        contact=2*np.sum(W*(ff-rr2)*H*dH)/d2
        vv=np.sum(W*(ff-rr2)**2*H*H)/d2
        nc=np.sum(W*dH*dH)/d2
        diag(contact**2<=4*vv*nc+1e-8*(1+contact**2))
        # Modular correction pairing on physical padded D contrast.
        X=np.sqrt(W)*H
        # square-root weights here have no signed orientation; norms still exact.
        dX=delta*X; ddX=delta**2*X
        diag(np.sum(dX*dX)<=E4/4+1e-10)
        diag(np.sum(ddX*ddX)<=12*E4/16+1e-10)
        lhs=abs(np.trace(X@X.T@ncomm(L,Q)))
        bound=2*np.linalg.norm(R,2)*(np.sum(dX*dX)+np.linalg.norm(X)*np.linalg.norm(ddX))
        diag(lhs<=bound+1e-9)


    # Unequal physical pads: check the complete signed ratios and contacts.
    for u,v,b in ((1,3,2),(3,1,2),(1,2,2),(2,1,4)):
        N=2*(u+v+2*b); t0=2*v+2*b
        Z=np.sum(lam**N); dz=np.trace(der(N))
        vals=[]; direct=[]; split=[]
        for t in (t0-2*b,t0-b,t0,t0+b,t0+2*b):
            a0,b0=Kpow(N-t),Kpow(t)
            value=np.trace(a0@H@b0@H)/Z
            dr=np.trace(der(N-t)@H@b0@H+a0@H@der(t)@H)/Z-value*dz/Z
            ds=np.trace(bulk(N-t)@H@b0@H+a0@H@bulk(t)@H+a0@dH@b0@H+a0@H@b0@dH)/Z-value*dz/Z
            vals.append(value); direct.append(dr); split.append(ds)
        X=(lam[:,None]**(u+b/2)*lam[None,:]**(v+b/2)*(lam[None,:]**b-lam[:,None]**b))*H/np.sqrt(Z)
        Y=4*np.sinh(b*delta/2)**2
        D=np.sum(X*X); E4=np.sum(Y*X*X)
        diag(near(dw@vals,D) and near(ew@vals,E4))
        diag(near(dw@direct,dw@split) and near(ew@direct,ew@split))
        if D>1e-10:
            ratio=E4/D
            diag(near((ew@direct-ratio*(dw@direct))/D,(ew@split-ratio*(dw@split))/D,2e-5))
            Xc=(lam[:,None]**(u+b/2)*lam[None,:]**(v+b/2)*(lam[None,:]**b-lam[:,None]**b))*dH/np.sqrt(Z)
            c=2*np.sum((Y-ratio)*X*Xc)/D
            var=np.sum((Y-ratio)**2*X*X)/D
            diag(c*c<=4*var*np.sum(Xc*Xc)/D+1e-8*(1+c*c))

def matrixlog(C):
    d,U=eigh(C)
    return (U*np.log(d))@U.T

prng=np.random.default_rng(165)
for i in range(48):
    n=5; O,_=np.linalg.qr(prng.normal(size=(n,n)))
    vals=np.exp(-prng.uniform(.1,1.1,n))
    C=(O*vals)@O.T
    E=(O*(prng.uniform(.1,1,n)*(-np.log(vals))))@O.T
    B=np.diag(prng.uniform(.02,.4,n)); H=np.diag(prng.normal(size=n))
    apply_matrix(1+i%4,B,C,E,H)

# Finite spectral Galerkin diagnostics for the defining SU(2) scalar
# class-function convolution and a single plaquette magnetic multiplication.
# This is a reduced class-function model, not the 4D physical spectrum.
for beta in (1.,2.,4.,8.):
    n=8; nodes=128
    theta=np.pi*np.arange(1,nodes+1)/(nodes+1)
    V=np.sqrt(2/(nodes+1))*np.sin(theta[:,None]*np.arange(1,n+1))
    B=V.T@((1-np.cos(theta))[:,None]*V)
    H=V.T@(np.cos(theta)[:,None]*V)
    orders=np.arange(1,n+1)
    c=ive(orders,beta)/ive(1,beta)
    e=beta*((ive(orders-1,beta)+ive(orders+1,beta))/(2*ive(orders,beta))-(ive(0,beta)+ive(2,beta))/(2*ive(1,beta)))
    apply_matrix(beta,B,np.diag(c),np.diag(e),H)

# Direct Fourier representation of both nonnegative filter kernels.
for w in (0.,.1,.5,1.,2.,4.,8.,16.):
    _,_,m,e=filters(np.array([w]))
    # m: sum of positive Laplace kernels; truncate and bound tail.
    a=2*np.pi*np.arange(1,20001)
    partial=np.sum(2/(w*w+a*a))
    diag(partial<=m[0]+1e-9 and m[0]-partial<1e-5)
    # logistic characteristic function and second antiderivative.
    if w==0: fun=lambda t: (np.pi/2)*t*t/np.cosh(np.pi*t)**2
    else: fun=lambda t: np.pi*(1-np.cos(w*t))/(w*w*np.cosh(np.pi*t)**2)
    # positive half, doubling density; w=0 includes the 1/2 variance.
    val=quad(fun,0,12,epsabs=1e-11)[0]
    diag(abs(val-e[0])<1e-8)

print(f'{exact} exact rational/symbolic assertions, {numerical} numerical diagnostics PASS')
