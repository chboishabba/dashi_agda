"""Finite arithmetic and numerical reference controls; not Wilson integration."""
from fractions import Fraction as F
from itertools import product
import sympy as s
import numpy as np
from scipy.integrate import quad

checks=0
# Exact Schur cancellation, with deliberately unshifted negative control.
for a,b,c,d in product(range(1,5),range(-2,3),range(-2,3),range(1,4)):
    H=s.Matrix([[a*a+b*b+1,a*c+b*d],[a*c+b*d,c*c+d*d+1]])
    B=s.Matrix([b,c]); h=H.inv()*B
    assert H*h==B; checks+=1
    v=s.Matrix([s.Symbol('v0'),s.Symbol('v1')]); q,t=s.symbols('q t')
    S=lambda v,q:(v.T*H*v)[0]/2+(v.T*B)[0]*q+10*q*q
    inc=s.expand(S(v-h*t,q+t)-S(v,q))
    assert all(s.diff(inc,z)==0 for z in v); checks+=1
    if B!=s.zeros(2,1):
        assert any(s.diff(S(v,q+t)-S(v,q),z)!=0 for z in v); checks+=1
# Exact Cauchy-Schwarz bound for finite normalized squared-root paths.
for x,y,u,v in product(range(-3,4),repeat=4):
    assert (x*u+y*v)**2 <= (x*x+y*y)*(u*u+v*v); checks+=1
# Finite compact torus comparator: density p(q,v) proportional to
# exp(k*cos(q)+lambda*cos(v+q)+eps*cos(q)*sin(v+q)).
# Shift q by t and v by -t. In w=v+q coordinates the only conditional
# dependence is eps*cos(q)*sin(w); at eps=0 the full conditional law agrees.
# Integrate on uniform periodic grid, compare Hellinger to Fisher path bound.
N=256; ang=np.arange(N)*2*np.pi/N; w=ang[None,:]; q=ang[:,None]
num=0
for eps,k,lam,t in product([0.,.01,.1,.4],[0.,1.],[.5,3.],[.1,.5,1.]):
    def conditional(q):
        z=lam*np.cos(w)+eps*np.cos(q)*np.sin(w); z-=z.max(axis=1,keepdims=True)
        z=np.exp(z); return z/z.sum(axis=1,keepdims=True)
    def marginal(q):
        return np.exp(k*np.cos(q[:,0]))*np.exp(lam*np.cos(w)+eps*np.cos(q)*np.sin(w)).mean(axis=1)
    p=conditional(q); pt=conditional(q+t); m=marginal(q); m/=m.sum()
    H2=((np.sqrt(p)-np.sqrt(pt))**2).sum(axis=1)
    def fisher(tau):
        p1=conditional(q+tau); score=-eps*np.sin(q+tau)*np.sin(w)
        centered=score-(p1*score).sum(axis=1,keepdims=True)
        return np.dot(m,(p1*centered**2).sum(axis=1))
    bound=t*quad(fisher,0,t,epsabs=1e-12)[0]/4
    assert np.dot(m,H2)<=bound+1e-12; num+=1
    if eps==0:
        assert np.max(H2)<1e-25; num+=1
    # Unaligned comparison: shift q but keep v, equivalent to translating w.
    if eps==0:
        z=np.exp(lam*np.cos(w+t)); z/=z.sum(axis=1,keepdims=True)
        assert ((np.sqrt(p)-np.sqrt(z))**2).sum(axis=1).min()>1e-7; num+=1
print(f'{checks} exact checks; {num} numerical compact reference checks PASS')
