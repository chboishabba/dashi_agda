"""W37 asymmetric compact warp and original moving AdS brane reverse.
Conditional Einstein action, no measured gravity or engineered signal.
"""
import math
import sympy as s
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

G=6.67430e-11
c=299792458.


def exact():
    y=s.symbols('y',real=True);A=s.Function('A')(y);B=s.Function('B')(y)
    coords=s.symbols('t x z w')+(y,)
    g=s.diag(-s.exp(2*A),*[s.exp(2*B)]*3,1);gi=g.inv()
    from functools import lru_cache
    @lru_cache(None)
    def C(i,j,k):return s.simplify(sum(gi[i,l]*(g[l,j].diff(coords[k])+g[l,k].diff(coords[j])-g[j,k].diff(coords[l]))/2 for l in range(5)))
    R=s.Matrix(5,5,lambda i,j:s.simplify(sum(C(k,i,j).diff(coords[k])-C(k,i,k).diff(coords[j])+sum(C(k,k,l)*C(l,i,j)-C(k,j,l)*C(l,i,k) for l in range(5)) for k in range(5))))
    a,b=A.diff(y),B.diff(y);U=A-B;W=s.exp(A+3*B)
    N=s.simplify(s.exp(-2*A)*R[0,0]+s.exp(-2*B)*R[1,1]);Ny=s.simplify(s.exp(-2*A)*R[0,0]+R[4,4])
    assert s.simplify(W*N-(W*U.diff(y)).diff(y))==0
    assert s.simplify(Ny-3*(a*b-b.diff(y)-b*b))==0
    assert s.simplify(Ny.subs(A,B).doit()+3*B.diff(y,2))==0
    # Explicit static asymmetric example: no independent energy source, but NEC fails.
    d,k=s.symbols('d k',positive=True);subs={A:d*(1-s.cos(k*y)),B:0}
    E=s.simplify(R-g*s.trace(gi*R)/2)
    Es=E.subs(subs,simultaneous=True).doit().applyfunc(s.simplify)
    assert Es[0,0]==0 and Es[4,4]==0
    assert s.simplify(Es[1,1].subs(y,s.pi/k)+d*k*k)==0
    # Original source Friedmann/conservation with dimensionless H, t, sigma=1.
    t=s.symbols('t',positive=True);H=1/t;rho=s.sqrt(1+H*H)-1
    p=-rho-rho.diff(t)/(3*H)
    assert s.simplify((rho+1)**2-1-H*H)==0
    assert s.simplify(rho+p-1/(3*t*t*s.sqrt(1+t**-2)))==0
    # Source-compatible canonical scalar on the homogeneous brane.
    phidot=s.sqrt(s.factor(rho+p));V=(rho-p)/2
    assert s.simplify(phidot**2/2+V-rho)==0
    assert s.simplify(phidot**2/2-V-p)==0
    assert s.simplify(phidot*(phidot.diff(t)+3*H*phidot)+V.diff(t))==0
    # Endpoint Kantorovich identity, weighted average bound used analytically.
    X,m,M=s.symbols('X m M',positive=True)
    assert s.expand((M-X)*(X-m)/X-(M+m-X-M*m/X))==0
    print('PASS direct 5D Ricci, warp null identities, asymmetric negative control, original brane source and moment bound',flush=True)


def brane(a,b):
    # Original a(t)=t, integrals from source Eq19, positive t.
    J=math.log(b/a)
    P=quad(lambda t:math.sqrt(1+t*t)/t**2,a,b,epsabs=1e-12,epsrel=1e-12)[0]
    Q=1/a-1/b
    rg=math.sqrt((P-Q)*(P+Q));delta=math.asinh(1/a)-math.asinh(1/b)
    assert 1-1e-12<=rg/J<=math.cosh(delta/2)+1e-12
    return J,rg,a*math.exp(rg)-b,delta


def numeric():
    for a,b in ((1,2),(.1,1),(2,3),(10,20)):
        print('original moving brane',a,b,'photon, bulk horizon, photon delay, rapidity excursion',brane(a,b),flush=True)
    J,rg,delay,delta=brane(1,2)
    assert abs(rg-.697797781099381)<1e-12 and abs(delay-.009322862731128)<1e-12
    # Time and energy-density conversion under tuned RS2 low-energy tensor G4.
    for ell in (.01,1.,1000.):
        sig=3*c**4/(4*math.pi*G*ell**2)
        print('AdS scale m',ell,'tension J/m3',sig,'rho at t=1',sig*(math.sqrt(2)-1),'same receiver delay s',delay*ell/c,flush=True)
    for gain in (.001,.01,.1,1.):
        de=2*math.acosh(1+gain);density_ratio=2*((1+gain)**2-1)
        assert abs(math.cosh(de)-1-density_ratio)<1e-12
        print('horizon fractional gain',gain,'necessary rapidity excursion',de,'min peak rho/sigma for H>=0',density_ratio,flush=True)
    # Constructive fast-layer travel for A=d(1-cos(y/ell)), B=0, endpoints at y=0.
    # Length normalized by ell. This path is an upper bound, not a geodesic optimum.
    for d in (.01,.1,.5):
        v=2*quad(lambda y:math.exp(-d*(1-math.cos(y))),0,math.pi)[0]
        threshold=v/(-math.expm1(-2*d))
        assert v+2*threshold*math.exp(-2*d)<2*threshold
        # Weighted horizontal null contraction negative part per coordinate volume;
        # exact integration equals twice maximum weighted U' for this single hump.
        y=brentq(lambda y:math.cos(y)+d*math.sin(y)**2,math.pi/2,math.pi)
        neg=2*d*math.exp(d*(1-math.cos(y)))*math.sin(y)
        print('static warp delta',d,'piecewise optical shortcut threshold D/ell',threshold,'weighted negative null integral times ell',neg,flush=True)
    # Explicit necessary lower bound on weighted negative null curvature.
    for d in (.01,.1,.5):
        J=quad(lambda y:math.exp(-d*(1-math.cos(y))),0,2*math.pi)[0]
        y=brentq(lambda y:math.cos(y)+d*math.sin(y)**2,math.pi/2,math.pi)
        neg=2*d*math.exp(d*(1-math.cos(y)))*math.sin(y)
        assert neg>=8*d/J
    # Endpoint distribution saturates reverse bound (two equal conformal weights).
    for delta in (.1,1.,3.):
        vals=np.array([1.,math.exp(delta)]);ratio=math.sqrt(vals.mean()*(1/vals).mean())
        np.testing.assert_allclose(ratio,math.cosh(delta/2),atol=1e-13)
    print('PASS original horizon replay, physical reverse scales, optical witness and sharp endpoint bound',flush=True)

if __name__=='__main__':exact();numeric()
