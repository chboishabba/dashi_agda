#!/usr/bin/env python3
"""PM58-60: literal gauge threshold, electric pressure, conditional prefix."""
import math
from fractions import Fraction as F
from itertools import product
from random import Random
import numpy as np
import sympy as s
from scipy.special import ive
N=0
def ck(v):
    global N
    assert bool(v)
    N+=1
# Original parity-even SU3L/R zero-mode charged and Cartan source.
x,z,a,b,t=s.symbols('x z a b t',real=True)
E=lambda i,j:s.eye(3)[:,i]*s.eye(3)[:,j].T
P=a*E(2,1); H=b*E(2,2)+t*E(1,0)
T1=(E(0,1)+E(1,0))/2; T2=(E(0,1)-E(1,0))/(2*s.I)
T3=s.diag(1,-1,0)/2; U=s.diag(-1,-1,2)/(2*s.sqrt(3))
ops=[(v,s.zeros(3)) for v in (T1,T2,T3,U)]+[(s.zeros(3),v) for v in (T1,T2,T3,U)]
def response(op):
    L,R=op; return (L*P-P*R,L*H-H*R)
rows=[response(op) for op in ops]
G=s.Matrix(8,8,lambda i,j:s.simplify(s.re(sum(s.trace(v.H*w) for v,w in zip(rows[i],rows[j])))))
charged=[0,1,4,5]; neutral=[2,3,6,7]
ck(G.extract(charged,charged)==s.diag(t*t/4,t*t/4,(a*a+t*t)/4,(a*a+t*t)/4))
ck(G.extract(charged,neutral)==s.zeros(4))
B=s.Matrix([[s.Rational(2,3),s.Rational(1,6),-s.Rational(1,3)],[s.Rational(1,6),s.Rational(2,3),-s.Rational(1,3)],[-s.Rational(1,3),-s.Rational(1,3),s.Rational(2,3)]])
poly=(z*s.eye(3)-B*s.diag(1-x/2,1-2*x,x)).det().expand()
ck(s.simplify((z*s.eye(4)-G.extract(neutral,neutral)).det()-z*(z*s.eye(3)-B*s.diag(a*a,b*b,t*t)).det())==0)
roots=[(F(0),F(2,5),-F(16,125)),(F(1,2),-F(5,8),-F(45,64)),(F(5,6),-F(31,40),F(6649,8000))]
for m,k,l in roots:
    f=s.Poly(poly.subs(z,m+k*x+l*x*x).expand(),x)
    for i in range(3):ck(f.coeff_monomial(x**i)==0)
# Fixed external illustrative coupling; heavy vector part only.
g=(1/.648**2+19/(48*math.pi**2)*math.log(math.sqrt(8)*10000/173))**-.5
heavy=[(F(1,4),F(1,8),F(0))]*2+roots[1:]
A=C=0.
for m,k,l in heavy:
    L=math.log(g*g*float(m)/8)
    d=float(m)*(2*L-2/3); dd=2*L+4/3
    A+=float(k)*d; C+=float(l)*d+float(k*k)*dd/2
A*=3*g**4/(64*math.pi**2); C*=3*g**4/(64*math.pi**2)
print('illustrative g, heavy vector A,C',g,A,C)
# SU2 electric eigenvalue c_n=2 I_n(beta)/beta. log-beta convexity
# from positive Bessel series; numerical tests with scaled Bessel values.
def logc(n,b):return math.log(2*ive(n,b)/b)+b
def dlog(n,b):return n-1+b*ive(n+1,b)/ive(n,b)
for b0,n,h in product((.5,2.,10.,40.),range(1,21),(.01,.1,.4)):
    for sign in (-1,1):
        ck(logc(n,b0*math.exp(sign*h))-logc(n,b0)+1e-10>=sign*h*dlog(n,b0))
# Finite noncommuting positive transfer model of exact polar electric form.
rng=np.random.default_rng(369)
for k in range(24):
    beta=2.+k/3; h=.1; n=5; M=np.diag(np.exp(rng.normal(size=n)/3))
    O=np.linalg.qr(rng.normal(size=(n,n)))[0]
    def mat(b):return O@np.diag([math.exp(logc(i,b)) for i in range(1,n+1)])@O.T
    C0=mat(beta); L=O@np.diag([dlog(i,beta) for i in range(1,n+1)])@O.T
    K=M@C0@M; ev,U=np.linalg.eigh(K); Kh=(U*np.sqrt(ev))@U.T; Ki=(U/np.sqrt(ev))@U.T
    ec,Uc=np.linalg.eigh(C0); Ch=(Uc*np.sqrt(ec))@Uc.T
    W=Ch@M@Ki; D=W.T@L@W; Kd=M@Ch@L@Ch@M
    ck(np.max(np.abs(W.T@W-np.eye(n)))<1e-10)
    ck(np.max(np.abs(Kh@D@Kh-Kd))<1e-9)
    for sign in (-1,1):
        ed,Ud=np.linalg.eigh(D); expD=(Ud*np.exp(sign*h*ed))@Ud.T
        ck(np.linalg.eigvalsh(M@mat(beta*math.exp(sign*h))@M-Kh@expD@Kh)[0]>-1e-8)
    X=K@rng.normal(size=(n,n)); lhs=np.sum(X*(Kd@np.linalg.solve(K,X)))
    rhs=np.sum((Kh@X)*(D@Ki@X)); ck(abs(lhs-rhs)<1e-7*max(1,abs(lhs)))
# Same-cut conditional paired prefix replaces, not adds to, conditional covariance.
r=Random(369); states=list(product((-1,1),repeat=2))
for _ in range(32):
    w={a:r.randrange(1,10) for a in states}; V={a:F(r.randrange(-5,6),3) for a in states}; K={a:F(r.randrange(-6,7),4) for a in states}; Z=sum(w.values())
    cov=sum(F(w[a],Z)*V[a]*K[a] for a in states)-sum(F(w[a],Z)*V[a] for a in states)*sum(F(w[a],Z)*K[a] for a in states)
    # Group ordered independent half pairs by unordered coordinate pairs.
    buckets={}
    for a,b in product(states,repeat=2):buckets.setdefault(tuple(tuple(sorted((u,v))) for u,v in zip(a,b)),[]).append((a,b))
    total=F(0)
    for Q,ab in buckets.items():
        def stats(p):
            st=[(a,b) for a,b in ab if a[:len(p)]==p]; mass=sum(w[a]*w[b] for a,b in st)
            if not mass:return (0,F(0),F(0))
            return mass,sum(w[a]*w[b]*(V[a]-V[b]) for a,b in st)/mass,sum(w[a]*w[b]*(K[a]-K[b]) for a,b in st)/mass
        m,u,v=stats(()); ck(u==v==0)
        for i in range(2):
            for p in product((-1,1),repeat=i):
                m,u,v=stats(p); mp,up,vp=stats(p+(1,)); mm,um,vm=stats(p+(-1,))
                if m and mp and mm:total+=F(mp*mm,m*Z*Z)*(up-um)*(vp-vm)/2
    ck(total==cov)
print(N,'checks PASS')
