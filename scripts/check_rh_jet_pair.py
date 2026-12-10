"""Exact signed endpoint-jet transport, plus non-certified zeta diagnostic.
No claim of an independent RH estimate or Lean kernel acceptance.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial
import sympy as sp

# Exact interior quadrature on each polynomial segment, degree <= 10.
x=sp.symbols('x'); nodes=[F(j,12) for j in range(1,12)]
weights=[F(sp.integrate(sp.expand(sp.prod((x-sp.Rational(b))/(sp.Rational(a)-sp.Rational(b)) for j,b in enumerate(nodes) if i!=j)),(x,0,1))) for i,a in enumerate(nodes)]
assert all(sum(w*v**k for w,v in zip(weights,nodes))==F(1,k+1) for k in range(11))
def integ(f,a,b,cuts=()):
    if b<a:return -integ(f,b,a,cuts)
    xs=sorted({a,b,*[v for v in cuts if a<v<b]})
    return sum((R-L)*sum(w*f(L+(R-L)*v) for w,v in zip(weights,nodes)) for L,R in zip(xs,xs[1:]))
coeff=[F(2),F(-3),F(1,4),F(1,8),F(-1,24),F(0),F(1,720)]
def C(k,s):return sum(v*F(factorial(j),factorial(j-k))*s**(j-k) for j,v in enumerate(coeff) if j>=k)
def jet(q,s):return sum((-1)**k*C(k,q)*(q-s)**k/factorial(k) for k in range(5))
def run():
    tests=0
    for t,r,a,Q in product([F(-1),F(0),F(2)], [F(1,2),F(1),F(3,2)], [F(0),F(1,2),F(1)], [F(1),F(2),F(3)]):
        L,R=t-r*Q,t+r*Q
        atoms=[(L,3),(R,5),(t-r*a,7),(t+r*a,11),(t,13),(t-r*Q/2,17),(t+r*Q/3,19)]
        mu=lambda y:1+y/8+y*y/16
        def pair(v,f,cuts=()):
            l,u=t-r*v,t+r*v
            return r**4*(sum(m*f(abs(y-t)/r) for y,m in atoms if l<y<=u)-integ(lambda y:f(abs(y-t)/r)*mu(y),l,u,[t,*cuts]))
        def A(v):return pair(v,lambda s:F(1))
        def P(k,v):return pair(v,lambda s:(v-s)**k/factorial(k))
        cuts=[abs(y-t)/r for y,m in atoms]
        for k in range(1,5):
            assert P(k,Q)==integ(lambda q:P(k-1,q),F(0),Q,cuts)
        upper=pair(Q,lambda s:jet(Q,s))
        U=lambda q:sum((-1)**(k-1)*C(k,q)*P(k,q) for k in range(1,5))
        assert upper==C(0,Q)*A(Q)-U(Q)
        fifth=integ(lambda q:C(5,q)*P(4,q),a,Q,cuts)
        lower=pair(Q,lambda s:jet(max(a,s),s),[t-r*a,t+r*a])
        assert fifth==upper-lower
        outer=integ(lambda q:C(1,q)*A(q),a,Q,cuts)
        clipped=pair(Q,lambda s:C(0,Q)-C(0,max(a,s)),[t-r*a,t+r*a])
        assert outer==clipped==U(Q)-U(a)+fifth
        assert lower+U(a)==pair(Q,lambda s:C(0,max(a,s)),[t-r*a,t+r*a])
        tests+=1
    print(f'PASS {tests*4} primitive-moment recurrences; {tests} signed upper jet identities; {tests} whole fifth pairs; {tests} clipped-wave/Abel comparisons; {tests} lower jet cancellations')

def diagnostic():
    import mpmath as mp
    mp.mp.dps=30
    t=mp.mpf(30); r=t/16; a=mp.mpf(1); Q=mp.mpf(6)
    zeros=[mp.im(mp.zetazero(j)) for j in range(1,13)]
    assert t-r*Q>0 and zeros[-1]>t+r*Q
    # Smooth rapidly decaying wave fixture; NOT selected W.
    def c(k,q):return mp.diff(lambda v:mp.exp(-v*v/4)*mp.cos(v),q,k)
    def j(q,s):return sum((-1)**k*c(k,q)*(q-s)**k/mp.factorial(k) for k in range(5))
    def mu(y):return (mp.re(mp.digamma(mp.mpf(1)/4+mp.j*y/2))-mp.log(mp.pi))/(2*mp.pi)
    def pair(f, v=Q):
        l,u=t-r*v,t+r*v
        cut=sorted({l,u,t,*[b for b in [t-r*a,t+r*a] if l<b<u]})
        return sum(f(abs(y-t)/r) for y in zeros if l<y<=u)-mp.quad(lambda y:f(abs(y-t)/r)*mu(y),cut)
    A=pair(lambda s:1)
    P=lambda k,v:pair(lambda s:(v-s)**k/mp.factorial(k),v)
    U=lambda v:sum((-1)**(k-1)*c(k,v)*P(k,v) for k in range(1,5))
    upper=pair(lambda s:j(Q,s)); lower=pair(lambda s:j(max(a,s),s))
    clip=pair(lambda s:c(0,Q)-c(0,max(a,s)))
    assert abs(upper-(c(0,Q)*A-U(Q)))<mp.mpf('1e-25')
    assert abs(clip-(U(Q)-U(a)+upper-lower))<mp.mpf('1e-25')
    print('Indexed zeta ordinates + actual digamma density, synthetic wave; unscaled:',*[mp.nstr(v,18) for v in (A,upper,lower,clip)])
    print('max residual',mp.nstr(max(abs(upper-(c(0,Q)*A-U(Q))),abs(clip-(U(Q)-U(a)+upper-lower))),8))
if __name__=='__main__':
    run(); diagnostic()
