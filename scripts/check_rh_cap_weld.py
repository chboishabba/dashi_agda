"""Exact split-cap and shell-density controls; optional actual zeta diagnostics.
No directed numerical enclosure or Lean kernel claim.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
import sympy as sp

X=sp.symbols('x'); weights=[1,-4,6,-4,1]
def pos(x):return max(F(0),x)
def cap(S,s0,s):return pos(S-max(s0,s))**4/24
def cdf(x,h):return sum(w*pos(x+(2-j)*h)**4 for j,w in enumerate(weights))/(24*h**4)
# Degree <= 6 polynomial on each open segment: exact interior rule.
nodes=[F(j,8) for j in range(1,8)]
ws=[F(sp.integrate(sp.expand(sp.prod((X-sp.Rational(b))/(sp.Rational(a)-sp.Rational(b)) for j,b in enumerate(nodes) if i!=j)),(X,0,1))) for i,a in enumerate(nodes)]
def integ(f,a,b,cuts=()):
    xs=sorted({a,b,*[v for v in cuts if a<v<b]})
    return sum((R-L)*sum(w*f(L+(R-L)*v) for w,v in zip(ws,nodes)) for L,R in zip(xs,xs[1:]))
def run():
    caps=stencils=0
    for t,S,s0 in product([F(-1),F(0),F(2)], [F(1),F(2),F(3)], [F(0),F(1,2),F(1)]):
        if s0>S:continue
        A,L,R,B=t-S,t-s0,t+s0,t+S
        atoms=[(A,3),(L,2),(t,5),(R,7),(B,11),(t+S/2,13)]
        mu=lambda y:1+y/8+y*y/16
        def mass(a,b):return sum(m for z,m in atoms if a<z<=b)-integ(mu,a,b)
        def pair(a,b,f,cuts=()):return sum(m*f(z) for z,m in atoms if a<z<=b)-integ(lambda y:mu(y)*f(y),a,b,cuts)
        k=lambda y:cap(S,s0,abs(y-t))
        whole=pair(A,B,k,[L,R]); middle=pair(L,R,k)
        assert whole==pair(A,L,k)+middle+pair(R,B,k)
        c=(S-s0)**4/24
        assert middle==c*mass(L,R)
        w=lambda s:(S-s)**3/6
        lhs=integ(lambda s:w(s)*mass(t-s,t+s),s0,S,[abs(z-t) for z,m in atoms])
        assert whole==lhs;caps+=1
        for h in [F(1,8),F(1,4),F(1,2)]:
            q=S; V=q+2*h
            if q<2*h:continue
            ks=[lambda y,j=j:cap(q+(j-2)*h,0,abs(y-t)) for j in range(5)]
            old=[pair(t-(q+(j-2)*h),t+(q+(j-2)*h),ks[j],[t]) for j in range(5)]
            common=[pair(t-V,t+V,ks[j],[t,t-(q+(j-2)*h),t+(q+(j-2)*h)]) for j in range(5)]
            assert old==common
            cuts=[t+sign*(q+j*h) for sign in [-1,1] for j in range(-2,3)]
            box=pair(t-V,t+V,lambda y:cdf(q-abs(y-t),h),cuts+[t])
            assert sum(w*v for w,v in zip(weights,common))==h**4*box;stencils+=1
    moments=0
    for h in [F(1,8),F(1,2),F(1),F(3,2)]:
        cuts=[-h,F(0),h]; d=lambda x:cdf(-x,h)-(1 if x<0 else 0)
        assert integ(d,-2*h,2*h,cuts)==0
        assert integ(lambda x:abs(x)*abs(d(x)),-2*h,2*h,cuts)==h*h/6
        assert integ(lambda x:x*d(x),-2*h,2*h,cuts)==h*h/6
        for m,b in product([F(-3),F(0),F(5)],[F(-2),F(0),F(7)]):
            assert integ(lambda x:d(x)*(m*x+b),-2*h,2*h,cuts)==m*h*h/6;moments+=1
    print(f'PASS {caps} half-open split caps; {stencils} common-window five-cap identities; {moments} exact signed density moment checks')

def actual_diagnostic():
    import mpmath as mp
    mp.mp.dps=35
    zeros=[mp.im(mp.zetazero(j)) for j in range(1,13)]
    t=mp.mpf(30); r=t/16; q=mp.mpf(4); h=mp.mpf('0.125'); V=q+2*h
    assert 0<t-r*V<t+r*V<zeros[-1]
    def mu(y):return (mp.re(mp.digamma(mp.mpf(1)/4+mp.j*y/2))-mp.log(mp.pi))/(2*mp.pi)
    def pair(v):
        a,b=t-r*v,t+r*v
        def k(y):return max(mp.mpf(0),v-abs(y-t)/r)**4/24
        return sum(k(z) for z in zeros if a<z<=b)-mp.quad(lambda y:mu(y)*k(y),[a,t,b])
    five=sum(w*pair(q+(j-2)*h) for j,w in enumerate(weights))/h**4
    def c(y):
        x=q-abs(y-t)/r
        if x<=-2*h:return mp.mpf(0)
        if x>=2*h:return mp.mpf(1)
        return sum(w*max(mp.mpf(0),x+(2-j)*h)**4 for j,w in enumerate(weights))/(24*h**4)
    cuts=sorted({t,t-r*V,t+r*V,*[t+sign*r*(q+j*h) for sign in [-1,1] for j in range(-2,3)]})
    direct=sum(c(z) for z in zeros if cuts[0]<z<=cuts[-1])-mp.quad(lambda y:mu(y)*c(y),cuts)
    sharp=sum(1 for z in zeros if t-r*q<z<=t+r*q)-mp.quad(mu,[t-r*q,t+r*q])
    print('actual zeta diagnostic (assumed indexed ordinates, no interval certification):')
    print('five / h^4:',mp.nstr(five,22),'direct:',mp.nstr(direct,22),'sharp:',mp.nstr(sharp,22),'abs discrepancy:',mp.nstr(abs(five-direct),6))
    assert abs(five-direct)<mp.mpf('1e-26')
if __name__=='__main__':
    run();actual_diagnostic()
