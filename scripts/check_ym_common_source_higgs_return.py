#!/usr/bin/env python3
"""Existing E6 Robin scalar source, conditional KK Weyl portal, signed return.
No new measured mass fit or full gravity/quantum/YM spectral claim.
"""
import numpy as np
import sympy as s
from fractions import Fraction as Q
from itertools import product
from scipy.integrate import solve_bvp
from scipy.optimize import brentq
from numpy.polynomial.legendre import leggauss

checks=0
def ck(v):
    global checks
    assert bool(v)
    checks+=1

a,b,t,L,mu=s.symbols('a b t lam mu',real=True)
X=s.Matrix([a,b,t])
V=a**4+a*a*t*t-2*a*a+b**4+4*b*b*t*t-2*b*b+t**4-2*t*t+2
W=-mu*t*t/2+L*t**4/2
F=V+2*W
G=s.Matrix([s.diff(V,x) for x in X]); H=s.hessian(V,X)
J=s.Matrix([s.diff(W,x) for x in X]); HW=s.hessian(W,X)
branch={a:s.sqrt(1-t*t/2),b:s.sqrt(1-2*t*t),mu:3+(2*L-s.Rational(13,2))*t*t}
ck(all(s.simplify(v.subs(branch))==0 for v in [s.diff(F,x) for x in X]))
HF=s.hessian(F,X).subs(branch).applyfunc(s.simplify)
ck(s.simplify(HF[2,2]-(HF[2,:2]*HF[:2,:2].inv()*HF[:2,2])[0]-t*t*(8*L-26))==0)
u=s.symbols('u',real=True); w=u-u*u-s.Rational(1,6)
ck(s.integrate(w,(u,0,1))==0); ck(s.diff(w,u).subs(u,0)==1); ck(s.diff(w,u).subs(u,1)==-1)
ck(s.integrate(s.diff(w,u)**2/2,(u,0,1))+w.subs(u,0)+w.subs(u,1)==-s.Rational(1,6))
# Effective mean potential F - eps^2 |grad W|^2/6; relaxation includes mean shift.
F1=-(J.dot(J))/6
fG=s.lambdify((a,b,t),G,'numpy'); fH=s.lambdify((a,b,t),H,'numpy')
fJ=s.lambdify((a,b,t,L,mu),J,'numpy'); fHW=s.lambdify((a,b,t,L,mu),HW,'numpy')
T=.0246; lam=4.; m=3+(2*lam-6.5)*T*T; scale=10000.
base=np.array([np.sqrt(1-T*T/2),np.sqrt(1-2*T*T),T])
H0=np.array(HF.subs({t:T,L:lam}),float)
j0=np.array(fJ(*base,lam,m),float).ravel()
shift=-np.linalg.solve(H0,np.array([s.diff(F1,x).subs(dict(zip(X,base))).subs({L:lam,mu:m}) for x in X],float))
# physical-radius conditional donor normalization, no mass fitting.
eps=scale*np.pi*1e-24/.1973269804e-15
print('eps',eps,'mean shift / eps^2',shift,'endpoint-midpoint / eps^2',-j0/4)
evals, evecs=np.linalg.eigh(H0)
print('homogeneous scalar mass GeV',np.sqrt(evals)*scale)
sub=dict(zip(X,base)); sub.update({L:lam,mu:m})
HF0=s.hessian(F,X)
H1=np.array(s.hessian(F1,X).subs(sub),float)
for i,x in enumerate(X): H1+=shift[i]*np.array(HF0.diff(x).subs(sub),float)
jet=evecs[:,0]@H1@evecs[:,0]
print('leading pole derivative in eps^2',jet,'mass shift GeV',scale*eps**2*jet/(2*np.sqrt(evals[0])))
# stable scaled momentum BVP: f'=eps^2 p, p'=grad V.
# Mean-aware initial estimate, no measured pole used.
ng,wg=leggauss(100); q=(ng+1)/2; weights=wg/2
for e in [.002,.001,eps]:
    e2=e*e; grid=np.linspace(0,1,101)
    init=np.vstack([base[:,None]+e2*(shift[:,None]+j0[:,None]*(grid-grid**2-1/6)),j0[:,None]*(1-2*grid)])
    def rhs(u,Y):
        av,bv,tv,pa,pb,pt=Y
        return np.vstack((e2*Y[3:],4*av**3+2*av*tv**2-4*av,4*bv**3+8*bv*tv**2-4*bv,2*av**2*tv+8*bv**2*tv+4*tv**3-4*tv))
    def bc(A,B): return np.r_[A[3:]-fJ(*A[:3],lam,m).ravel(),B[3:]+fJ(*B[:3],lam,m).ravel()]
    sol=solve_bvp(rhs,bc,grid,init,tol=1e-10,max_nodes=4000)
    ck(sol.success); ck(np.max(np.abs(bc(sol.y[:,0],sol.y[:,-1])))<1e-9)
    vals=sol.sol(q)[:3]; mean=vals@weights
    err=np.linalg.norm((mean-base)/e2-shift)
    print('BVP eps',e,'mean',mean,'shift discrepancy',err,'endpoint-mid',sol.sol(0)[:3]-sol.sol(.5)[:3])
    ck(err<.05 if e>.001 else err<.02 if e>.0002 else err<.002)
    # Original quadratic form in orthonormal Neumann cosine trial basis.
    # Separate constant block and nonconstant derivative stiffness; solve
    # energy-dependent Schur instead of diagonalizing huge full matrix.
    for n in (4,8,16):
        psi=np.vstack([np.ones_like(q)]+[np.sqrt(2)*np.cos(k*np.pi*q) for k in range(1,n+1)])
        left=np.array([1]+[np.sqrt(2)]*n); right=left*(-1.)**np.arange(n+1)
        K=np.zeros((3*(n+1),3*(n+1)))
        for i in range(len(q)):
            K+=weights[i]*np.kron(np.outer(psi[:,i],psi[:,i]),fH(*vals[:,i]))
        K+=np.kron(np.outer(left,left),fHW(*sol.sol(0)[:3],lam,m))+np.kron(np.outer(right,right),fHW(*sol.sol(1)[:3],lam,m))
        K+=np.diag(np.repeat((np.pi*np.arange(n+1)/e)**2,3))
        C=K[:3,:3]; B=K[:3,3:]; D=K[3:,3:]
        ck(np.linalg.eigvalsh(D)[0]>100)
        def Smin(z): return np.linalg.eigvalsh(C-z*np.eye(3)-B@np.linalg.solve(D-z*np.eye(3*n),B.T))[0]
        pole=brentq(Smin,0,.02,xtol=1e-14)
        ck(abs(Smin(pole))<1e-10)
        if n==16:
            print('Ritz pole eps',e,'mass GeV',np.sqrt(pole)*scale,'relative squared shift',pole/evals[0]-1)
            tail=1/3-sum(8/(k*np.pi)**2 for k in range(2,n+1,2))
            Jw=fHW(*base,lam,m)@evecs[:,0]
            ck(abs((pole-evals[0])/e2-jet-tail*(Jw@Jw))<.06)
# exact zero-mode Einstein-frame mixed derivative from bulk and brane weights
r,fb,fp=s.symbols('r fb fp',real=True); U=s.exp(-r)*fb+s.exp(-2*r)*fp
ck(s.diff(U,r).subs({r:0,fp:-fb})==fb)
# Here fb/fp stand for gradients along the same canonical h, not potentials.
# q=f_rad*r; f_rad=sqrt(3/2)*Mpl.
Mpl=2.435e18; fr=np.sqrt(1.5)*Mpl
portal=scale**3*np.array(fG(*base),float).ravel()/fr
# Above expression uses old homogeneous stationary source, scalar bulk only.
print('conditional radion mass-square portal GeV^2',portal)
# target measured value is used only after computing the source.
mt=125.065
print('required zero-mode relaxed quartic (static, target only)',3.25+(mt/(scale*T))**2/8)
# Schur energy/metric and residual relation for a signed source port.
d,z,c=s.symbols('d z c',positive=True)
ck(s.factor(c*c/(d-z)-c*c/d-z*c*c/(d*(d-z)))==0)
# Positive response form with full inaccessible component removed.
for i in range(1,20):
    rng=np.random.default_rng(i); R=rng.normal(size=(7,7)); A=R.T@R+np.eye(7)
    P=np.linalg.qr(rng.normal(size=(7,3)))[0]; b0=rng.normal(size=7)
    x=P@np.linalg.solve(P.T@A@P,P.T@b0)
    J=b0@x; ck(abs(J-x@A@x)<1e-10); ck(J<=np.linalg.norm(P.T@b0)**2/np.linalg.eigvalsh(A)[0]+1e-10)
    y=x+rng.normal(size=7); y=P@(P.T@y); ck(abs((2*b0@y-y@A@y)+(y-x)@A@(y-x)-J)<1e-9)
# Exact independent-colour biased Walsh stress compiler.  Two original
# four-link plaquettes sharing e=0, selected independent sites 1 and 4;
# use both literal replicas and all actual partial two-face star terms.
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def conj(x): return (x[0],-x[1],-x[2],-x[3])
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def st(q,f): return conj(mul(mul(q[f[1]],conj(q[f[2]])),conj(q[f[3]])))
axes=[tuple(int(i==j) for i in range(4)) for j in range(4)]
q8=axes+[tuple(-v for v in a) for a in axes]
from random import Random
rng=Random(369)
faces=[(0,1,2,3),(0,4,5,6)]
for seed in range(40):
    U=[rng.choice(q8) for _ in range(7)]; Vv=[rng.choice(q8) for _ in range(7)]
    def data(x,y):
        u=U.copy(); v=Vv.copy()
        if x<0: u[1],v[1]=v[1],u[1]
        if y<0: u[4],v[4]=v[4],u[4]
        def mark(q):
            r1,r2=[st(q,f) for f in faces]; tr1,tr2=dot(q[0],r1),dot(q[0],r2)
            r=tuple(2*a+3*b for a,b in zip(r1,r2)); z=dot(q[0],r)
            return 2*tr1+3*tr2,10*(5-z)-dot(r,r)+z*z,tr1*tr2
        a,k,w=mark(u); b,l,z=mark(v)
        return a+b,k-l,w-z
    xy=list(product((1,-1),repeat=2)); table=[data(*p) for p in xy]
    ck(sum(x*y*v[0] for (x,y),v in zip(xy,table))==0)
    weights=[Q(2)**v[0] for v in table]; Z=sum(weights); weights=[w/Z for w in weights]
    def E(v): return sum(w*x for w,x in zip(weights,v))
    m1=E([x for x,y in xy]); m2=E([y for x,y in xy]); ck(E([x*y for x,y in xy])==m1*m2)
    W=[v[2] for v in table]; K=[v[1] for v in table]
    basis=[[x-m1 for x,y in xy],[y-m2 for x,y in xy],[(x-m1)*(y-m2) for x,y in xy]]
    norms=[E([x*x for x in b]) for b in basis]
    for i,j in ((0,1),(0,2),(1,2)): ck(E([x*y for x,y in zip(basis[i],basis[j])])==0)
    cov=E([w*k for w,k in zip(W,K)])-E(W)*E(K)
    ck(cov==sum(E([w*b for w,b in zip(W,c)])*E([k*b for k,b in zip(K,c)])/n for c,n in zip(basis,norms)))
# Exact higher-mark harmonics invisible after conditional biased projection
# onto singleton and pair degrees (independent-colour model).
for n in (3,4,5):
    states=list(product((1,-1),repeat=n)); ms=[Q(i+1,2*n+1) for i in range(n)]
    def pr(xs):
        z=Q(1)
        for i,x in enumerate(xs): z*=x
        return z
    p=[pr((1+m*x)/2 for m,x in zip(ms,z)) for z in states]
    E=lambda z:sum(x*y for x,y in zip(p,z))
    B=[[pr(z[i]-ms[i] for i in range(n) if mask>>i&1) for z in states] for mask in range(1,1<<n)]
    K=[sum(Q((mask%5)-2)*B[mask-1][j] for mask in range(1,1<<n) if mask.bit_count()<=2) for j in range(len(states))]
    W=[Q(rng.randrange(-5,6)) for z in states]
    for mask in range(1,1<<n):
        if mask.bit_count()>2: ck(E([x*y for x,y in zip(K,B[mask-1])])==0)
    val=sum(E([x*y for x,y in zip(W,B[m-1])])*E([x*y for x,y in zip(K,B[m-1])])/E([x*x for x in B[m-1]]) for m in range(1,1<<n) if m.bit_count()<=2)
    ck(val==E([w*k for w,k in zip(W,K)])-E(W)*E(K))
print(checks,'checks PASS')
