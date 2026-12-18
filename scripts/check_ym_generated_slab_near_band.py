"""TG121: generated two-step Wilson insertion and original trace band checks."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import sympy as s
import numpy as np
from scipy.special import ive

exact=0; numeric=0
def ck(p):
    global exact
    assert bool(p)
    exact+=1
# Symbolic expansion at fixed scaled relative-loop coordinate k.
e,k,u=s.symbols('e k u')
r=6*s.sqrt(1-k*e/3)
m=1-3*e/(2*r)+3*e**2/(8*r**2)
c=s.series(6*m/r,e,0,3).removeO().expand()
ck(s.expand(c-(1+(k/6-s.Rational(1,4))*e+(k*k/24-k/12+s.Rational(1,96))*e**2))==0)
G=(u-k)/6; J=(k/6-s.Rational(1,4))*u/6-k*k/24+k/12
ck(s.expand(s.series((1-c)/e+c*u/6-(s.Rational(1,4)-e/96),e,0,2).removeO()-G-e*J)==0)
ck(s.simplify(6*G.subs(u,2*k)-k)==0)
ck(s.simplify(6*J.subs(u,2*k)-k*k/12)==0)
# Original finite positive transfer, two-step insertion may be nonsymmetric.
# Conditional expectation on an eliminated coordinate in a two-step bridge.
W=s.Matrix([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
for seed in range(1,9):
    lam=[s.Integer(1),s.Rational(seed+1,3*(seed+2)),s.Rational(1,seed+4),s.Rational(1,seed+5)]
    K=W*s.diag(*lam)*W.T
    ck(all(t>0 for t in K)); K2=K*K
    h=s.Matrix([seed%3-1,2,-3,seed%5]); H=s.diag(*h)
    B=K*H*K
    # State bits: retain first bit at centre; exact conditioned centre law.
    Gf={}
    for x,y,c0 in product(range(4),range(4),range(2)):
        ids=[2*c0,2*c0+1]; w=[K[x,z]*K[z,y] for z in ids]
        Gf[x,y,c0]=sum(w0*h[z] for w0,z in zip(w,ids))/sum(w)
    C=s.Matrix(4,4,lambda x,y:sum(K[x,z]*K[z,y]*Gf[x,y,z//2] for z in range(4)))
    ck(B==C)
    # A general signed error on a local path, not necessarily reflection even.
    vals={(x,z,y):s.Rational(((x+2*z+seed*y)**2+seed)%13-6,7) for x,z,y in product(range(4),repeat=3)}
    R=s.Matrix(4,4,lambda x,y:sum(K[x,z]*K[z,y]*vals[x,z,y] for z in range(4)))
    M=W.T*R*W
    for b,l,rp in [(2,0,0),(2,1,2),(4,2,1)]:
        i=l+b//2;j=rp+b//2;T=i+j+b;Z=sum(x**(2*T) for x in lam)
        # One literal periodic moment; 2T-2 is the complement of the width-2 path.
        Kr=K**(2*T-2)
        moment=sum(K[x,z]*K[z,y]*Kr[y,x]*vals[x,z,y]**2 for x,z,y in product(range(4),repeat=3))/Z
        BL=K**(T-2)*R;BR=R*K**(T-2)
        norm=lambda X:sum(t*t for t in X)/Z
        ck(norm(BL)<=moment);ck(norm(BR)<=moment)
        orig=K**i*(H*K**b-K**b*H)*K**j
        inserted=K**(i-1)*(C*K**b-K**b*C)*K**(j-1)
        ck(orig==inserted)
        for v in [s.Rational(1,4),s.Rational(1,2),s.Rational(3,4),s.Integer(1)]:
            f=1-v**b
            dn=0;d=0
            for p,q in product(range(4),repeat=2):
                w=lam[p]**(2*(i-1))*lam[q]**(2*(j-1))*(lam[p]**b-lam[q]**b)**2*M[p,q]**2/Z
                d+=w
                if min(lam[p],lam[q])>=v*max(lam[p],lam[q]):dn+=w
            ck(dn<=d);ck(dn<=f*f*(norm(BL)+norm(BR)));ck(dn<=2*f*f*moment)
# Actual S^3 conditional formula on synthetic six-unit-staple exteriors.
# Not full Wilson equilibrium; scaled Bessel ratios avoid overflow.
rng=np.random.default_rng(121)
max_ratio=0.0
for beta in [2.,4.,8.,16.,32.,64.,128.,256.]:
    for scale in [0.02,0.15,0.5,1.,3.]:
        for _ in range(8):
            w=rng.normal(size=(6,4))*scale/np.sqrt(beta);w[:,0]+=1.;w/=np.linalg.norm(w,axis=1)[:,None]
            S=w.sum(0);r=np.linalg.norm(S);m=ive(2,beta*r)/ive(1,beta*r)
            U=beta*(6-w@S);k=beta*(36-r*r)/12
            hbar=beta*(1-m*(w@S)/r);base=beta*(1-ive(2,6*beta)/ive(1,6*beta))
            G=(U-k)/6;J=(k/6-0.25)*U/6-k*k/24+k/12
            err=hbar-base-G-J/beta
            # Diagnostic of the uniform cubic envelope, not a proof of its constant.
            ratio=np.max(np.abs(err))*beta**2/(1+k)**3
            assert np.isfinite(ratio) and ratio<2
            max_ratio=max(max_ratio,ratio);numeric+=1
            assert abs(sum(G)-k)<1e-8 and abs(sum(J)-k*k/12)<1e-7;numeric+=2
# Exact retained slow control: even zero replacement error leaves collapsing contrast.
for n in [2,4,8,16,32,64]:
    z=(1-F(1,n*n))**(2*n);ck((1-z)**2/z<=F(16,n*n))
print(f'{exact} exact rational/symbolic assertions PASS; {numeric} numerical checks PASS; max envelope diagnostic {max_ratio:.6g}')
b=Path(__file__).read_bytes();print('git blob',hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest())
