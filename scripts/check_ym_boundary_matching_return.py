#!/usr/bin/env python3
"""PM43-45: E6 boundary matching and exact Wilson dominant pivot return."""
import math
from itertools import product
from fractions import Fraction as Q
import sympy as s
import numpy as np
from random import Random
N=0
def ck(v):
    global N
    assert bool(v)
    N+=1
# Original three-amplitude source. The heavy block is evaluated at its
# stationary solution with the light background held fixed.
a,b,t,L,mu=s.symbols('a b t L mu',real=True)
V=a**4+a*a*t*t-2*a*a+b**4+4*b*b*t*t-2*b*b+t**4-2*t*t+2
sub={a:s.sqrt(1-t*t/2),b:s.sqrt(1-2*t*t)}
ck(s.simplify(s.diff(V,a).subs(sub))==0)
ck(s.simplify(s.diff(V,b).subs(sub))==0)
ck(s.simplify(s.hessian(V,(a,b)).subs(sub)-s.diag(8-4*t*t,8-16*t*t))==s.zeros(2))
x,c,M,Qr=s.symbols('x c M Qr',positive=True)
f=(M-c*x)**2*(s.log((M-c*x)/Qr)-s.Rational(3,2))
ck(s.simplify(s.diff(f,x,2).subs(x,0)/2-c*c*s.log(M/Qr))==0)
ck(s.simplify(s.diff(f,x,3).subs(x,0)/6+c**3/(3*M))==0)
ck(s.simplify(s.diff(f,x).subs(x,0)+2*M*c*(s.log(M/Qr)-1))==0)
# Independent allowed boundary operator: same value and first variation,
# different Hessian. X is the actual even-block norm on the source slice.
d,t0=s.symbols('d t0',real=True)
P=d*(t*t-t0*t0)**2/2
ck(P.subs(t,t0)==0); ck(s.diff(P,t).subs(t,t0)==0)
ck(s.simplify(s.diff(P,t,2).subs(t,t0)-4*d*t0*t0)==0)
# Two endpoint contribution and original static inverse target.
ck(s.expand(s.diff(2*P,t,2).subs(t,t0)-8*d*t0*t0)==0)
scale=10000.; h=246.; mt=125.065
need=3.25+(mt/h)**2/8-4
print('static quartic shift target',need)
for ratio in [1,math.sqrt(8),5,10]:
    dc=272/(64*math.pi**2)*math.log(8/ratio**2)
    mass2coeff=-2*8*20*(math.log(8/ratio**2)-1)/(64*math.pi**2)
    print('heavy zero-mode threshold mu/vH',ratio,'quartic',dc,'quadratic',mass2coeff)
# Boundary Green of original short-interval dimensionless comparison.
# Exact rank-two determinant relative to Neumann reference, p high.
eps=scale*math.pi*1e-24/.1973269804e-15
lam=4.; mu2=3.00090774
for e in [eps,.01,.2,1.]:
    for p in [10.,100.,1e4,1e6]:
        k=e*math.sqrt(p*p+6); A=e/math.sqrt(p*p+6)
        # diagonal coth and offdiag csch, evaluated stably
        r=math.exp(-k); G0=A*np.array([[(1+r*r)/(1-r*r),2*r/(1-r*r)],[2*r/(1-r*r),(1+r*r)/(1-r*r)]])
        G=np.linalg.solve(np.eye(2)-mu2*G0,G0)
        ck(np.linalg.eigvalsh(G)[0]>0)
        # Compare determinant expansion analytically and by eigenvalues.
        v=np.linalg.eigvalsh(G); z=6*lam
        coef=-z*z*np.trace(G@G)/4
        ck(abs(coef+z*z*sum(v*v)/4)<1e-9*max(1,abs(coef)))
        if k>30 and p>=1e4:
            ck(abs(coef*p*p/(-z*z*e*e/2)-1)<.002)
print('boundary-only asymptotic quartic integrand coefficient',-18*lam*lam*eps*eps)
# Actual original Wilson two-face star with one eliminated sign, exact
# rational positive weights using base 2, and dominant character pivot.
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def conj(x):return (x[0],-x[1],-x[2],-x[3])
def tr(q,f):return mul(mul(q[f[0]],q[f[1]]),mul(conj(q[f[2]]),conj(q[f[3]])))[0]
def ch(a,x):return (-1)**((a&x).bit_count()&1)
axes=[tuple(int(i==j) for i in range(4)) for j in range(4)]
q8=axes+[tuple(-z for z in v) for v in axes]; rng=Random(369)
faces=[(0,1,2,3),(0,4,5,6)]
for seed in range(24):
    U=[rng.choice(q8) for _ in range(7)]; R=[rng.choice(q8) for _ in range(7)]
    H=[]; A=[]
    for x in range(64):
        val=[]
        for bit in (0,1):
            y=(x<<1)|bit
            u=[R[i] if y>>i&1 else U[i] for i in range(7)]
            r=[U[i] if y>>i&1 else R[i] for i in range(7)]
            val.append(sum(w*(tr(u,f)+tr(r,f)) for w,f in zip((2,3),faces)))
        H.append(Q(val[0]-val[1],2)); A.append(Q(val[0]+val[1],2))
    coeff=[sum(h*ch(j,x) for x,h in enumerate(H))/64 for j in range(64)]
    for j,v in enumerate(coeff):
        if j.bit_count() not in (1,3):ck(v==0)
    for x,h in enumerate(H): ck(h==sum(v*ch(j,x) for j,v in enumerate(coeff)))
    # Exact marginalization and source-conditional product for arbitrary marks.
    for x,h in enumerate(H):
        w=[Q(2)**int(A[x]+h),Q(2)**int(A[x]-h)]
        p=w[0]/sum(w); m=2*p-1
        f0,f1,g0,g1=[Q(rng.randrange(-5,6),3) for _ in range(4)]
        ck(p*(f0+f1)*(g0+g1)+(1-p)*(f0-f1)*(g0-g1)==(f0+m*f1)*(g0+m*g1)+(1-m*m)*f1*g1)
# General dominant-pivot formula incl signed nonlinear generated terms.
# Exact positive rational odds at integer couplings in units log 2.
for seed in range(60):
    masks=rng.sample(range(1,16),4); J=rng.choice([-9,9]); cs=[rng.randint(-2,2) for _ in range(3)]
    margin=abs(J)-sum(abs(v) for v in cs); ck(margin>0)
    for x in range(16):
        tau=(1 if J>0 else -1)*ch(masks[0],x)
        hh=J*ch(masks[0],x)+sum(v*ch(a,x) for a,v in zip(masks[1:],cs))
        ell=abs(J)+(1 if J>0 else -1)*sum(v*ch(masks[0]^a,x) for a,v in zip(masks[1:],cs))
        ck(tau*hh==ell>=margin)
        z=Q(2)**(-2*ell); Z=(Q(2)**hh+Q(2)**(-hh))/2
        ck(Z==Q(2)**ell*(1+z)/2)
        ck(z<=Q(2)**(-2*margin))
        p=1/(1+z); ck(1-p<=Q(2)**(-2*margin))
        # Full mark/stress covariance on a generated one-coordinate fibre.
        f0,f1,g0,g1=[Q(rng.randrange(-7,8),5) for _ in range(4)]
        f=f0+tau*f1; g=g0+tau*g1
        F=p*f+(1-p)*(f0-tau*f1); G=p*g+(1-p)*(g0-tau*g1)
        cov=4*p*(1-p)*f1*g1
        ck(abs(F-f)<=2*abs(f1)*z)
        ck(abs(cov)<=4*abs(f1*g1)*z)
        ck(F*G+cov==p*f*g+(1-p)*(f0-tau*f1)*(g0-tau*g1))
print(N,'checks PASS')
