#!/usr/bin/env python3
"""PM46-48: source metric, partial scale matching and Wilson gauge-orbit bounds.
Exact finite algebra and numerical diagnostics; no physical gap or Higgs fit.
"""
from fractions import Fraction as F
from itertools import product
from math import pi, sqrt, exp, tanh, log, cosh
import sympy as s
from scipy.integrate import quad
N=0
def ck(v):
    global N
    assert bool(v)
    N+=1
# SI defining values; hbar contains the exact mathematical pi.
e=F('1.602176634e-19'); hc=F('6.62607015e-34')*299792458
E=F('125.065')*10**9*e
length=float(hc/E)/(2*pi)
print('125.065 GeV energy J',float(E),'inverse energy length m',length)
# Canonical normalization of the complex source: Z vH^2 |D Chi|^2.
Z,vH,t,g=s.symbols('Z vH t g',positive=True)
chi=s.zeros(3); chi[1,0]=t; chi[2,2]=1
T=s.Matrix([[0,s.Rational(1,2),0],[s.Rational(1,2),0,0],[0,0,0]])
ck(s.trace((T*chi).H*(T*chi))==t*t/4)
mW2=2*Z*vH**2*g**2*s.trace((T*chi).H*(T*chi))
h=s.sqrt(2*Z)*vH*t
ck(s.simplify(mW2-g*g*h*h/4)==0)
C=s.symbols('C',real=True)
ck(s.simplify(vH**4*C*t**4-C*h**4/(4*Z**2))==0)
# Restricted heavy determinant scale cancellation at fixed source vH.
ell=s.symbols('ell',real=True)
a=-5/s.pi**2*(s.log(8)-2*ell-1)
b=17/(4*s.pi**2)*(s.log(8)-2*ell)
ck(s.diff(a,ell)==10/s.pi**2); ck(s.diff(b,ell)==-17/(2*s.pi**2))
# Endpoint quartic divergence: G0 diagonal at large p, exponential
# cross-endpoint terms do not contribute to the power series.
z,eps,u=s.symbols('z eps u',positive=True)
g0=eps*z/s.sqrt(1+6*z*z)
series=s.series(2*(g0/(1-u*g0))**2,z,0,5).removeO().expand()
ck(s.simplify(series-(2*eps**2*z**2+4*u*eps**3*z**3+(6*u**2*eps**4-12*eps**2)*z**4))==0)
# Actual flat-star counterexample: central edge x->y, six distinct
# length-three detours x->u_j->v_j->y; plaquette q_i path^{-1}.
# First replica identity; second pure gauge with x=-1,y=1,u=i,v=1.
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def cj(x):return (x[0],-x[1],-x[2],-x[3])
def neg(x):return tuple(-v for v in x)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
one=(1,0,0,0); ii=(0,1,0,0)
q=[one]*4; r=[neg(one),ii,ii,one]
def tr(q):return mul(q[0],cj(mul(mul(q[1],q[2]),q[3])))[0]
ck(tr(q)==tr(r)==1)
def face_field(z):
    val=[]
    for sign in (1,-1):
        p=[]; w=[]
        for a,b,k in zip(q,r,(sign,*z)):
            p.append(a if k==1 else b); w.append(b if k==1 else a)
        val.append(tr(p)+tr(w))
    return F(val[0]-val[1],2)
for z0 in product((1,-1),repeat=3): ck(face_field(z0)==z0[0]+z0[1])
# Reordering the unordered pair only flips signs of characters; no
# change to coefficient magnitudes. In six disjoint exterior supports
# largest coefficient beta, l1 norm 4 beta+8 s.
for B in (1,3,10,100):
    for S in (0,F(1,10),F(B,2),B):
        if S>B: continue
        cs=[B,B,B,B]+[S]*8
        ck(2*max(cs)-sum(cs)==-2*B-8*S)
# Actual local star force comparison with original independent copies.
# General quaternion fixtures, exact bound on e_q via weighted Cauchy.
from random import Random
rng=Random(369)
axes=[tuple(int(i==j) for i in range(4)) for j in range(4)]
q8=axes+[neg(v) for v in axes]
for seed in range(128):
    a,b=rng.choice(q8),rng.choice(q8)
    w=[3,3,2,2,2,2]; B=sum(w)
    S=[]; D=[]
    for v in (a,b):
        vs=[rng.choice(q8) for _ in w]
        staple=tuple(sum(c*x[i] for c,x in zip(w,vs)) for i in range(4))
        debt=sum(c*(1-dot(v,x)) for c,x in zip(w,vs))
        err=tuple(x-B*y for x,y in zip(staple,v))
        ck(dot(err,err)<=2*B*debt)
        S.append(staple); D.append(debt)
    diff=tuple(x-y for x,y in zip(a,b)); delta=dot(diff,diff)
    field=F(dot(diff,tuple(x-y for x,y in zip(*S))),2)
    ck((field-F(B*delta,2))**2<=B*sum(D)*delta)
# Haar chord length density on S^3, exact integral and numerical
# flat-orbit susceptibility scaling (not an equilibrium sampler).
r=s.symbols('r',nonnegative=True)
ck(s.integrate(16/s.pi*s.sin(r)**2*s.cos(r)**2,(r,0,s.pi/2))==1)
lo=sqrt(3)/(3*pi)
for B in (1,4,16,64,256,1024):
    def density(r): return 2/pi*r*r*sqrt(max(0,1-r*r/4))
    cap=quad(density,0,1/sqrt(B))[0]
    ck(cap>=lo*B**(-1.5))
    def susceptibility(x):
        u=exp(-B*x*x)
        return density(x)*4*u/(1+u)**2
    val=quad(susceptibility,0,2,epsabs=1e-13)[0]
    ck(val>=lo*B**(-1.5)/cosh(.5)**2)
    ck(val<=4/sqrt(pi)*B**(-1.5))
    print('flat orbit B',B,'E sech^2',val,'scaled',val*B**1.5)
print(N,'checks PASS')
