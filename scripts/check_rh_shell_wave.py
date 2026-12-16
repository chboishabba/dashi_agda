"""Signed shell-wave transfer; exact rational polynomial controls.
Synthetic atoms/density only; no actual zero-distribution sign certificate.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, comb
import sympy as sp

x=sp.symbols('x'); w=[1,-4,6,-4,1]
def pos(x):return max(F(0),x)
def cdf(x,h):return sum(c*pos(x+(2-j)*h)**4 for j,c in enumerate(w))/(24*h**4)
def pdf(x,h):return sum(c*pos(x+(2-j)*h)**3 for j,c in enumerate(w))/(6*h**4)
# Exact degree <= 10 integration on each polynomial piece.
nodes=[F(j,12) for j in range(1,12)]
weights=[F(sp.integrate(sp.expand(sp.prod((x-sp.Rational(b))/(sp.Rational(a)-sp.Rational(b)) for j,b in enumerate(nodes) if i!=j)),(x,0,1))) for i,a in enumerate(nodes)]
assert all(sum(w*v**k for w,v in zip(weights,nodes))==F(1,k+1) for k in range(11))
def integ(f,a,b,cuts=()):
    xs=sorted({a,b,*[v for v in cuts if a<v<b]})
    return sum((R-L)*sum(w*f(L+(R-L)*v) for w,v in zip(weights,nodes)) for L,R in zip(xs,xs[1:]))

def check():
    moments=0
    for h in [F(1,8),F(1,4),F(1),F(2)]:
        cuts=[j*h for j in range(-2,3)]
        for k,m in enumerate([F(1),F(0),h*h/3,F(0),3*h**4/10]):
            assert integ(lambda u:u**k*pdf(u,h),-2*h,2*h,cuts)==m;moments+=1
        assert integ(lambda u:u**3*cdf(-u,h),F(0),2*h,cuts)==3*h**4/80
    # Wave fixture (degree <= 6), normalized radius s, clipped at a,Q.
    coeff=[F(2),F(-3),F(1,4),F(1,8),F(-1,24),F(0),F(1,720)]
    def C(k,s):return sum(v*F(factorial(j),factorial(j-k))*s**(j-k) for j,v in enumerate(coeff) if j>=k)
    def avg(s,h,a,Q):
        return integ(lambda u:pdf(u,h)*C(0,min(Q,max(a,s+u))),-2*h,2*h,[j*h for j in range(-2,3)]+[a-s,Q-s])
    def err(s,h,a,Q):
        return integ(lambda q:C(1,q)*(cdf(q-s,h)-(1 if s<=q else 0)),a,Q,[s+j*h for j in range(-2,3)])
    cases=interiors=quartic=0
    for a,Q,h in product([F(0),F(1,2)], [F(2),F(4)], [F(1,8),F(1,4),F(1,2)]):
        for s in [a-2*h,a-h,a,a+h,a+2*h,(a+Q)/2,Q-2*h,Q-h,Q,Q+h,Q+2*h]:
            e=err(s,h,a,Q)
            assert e==C(0,min(Q,max(a,s)))-avg(s,h,a,Q);cases+=1
            if a+2*h<=s<=Q-2*h:
                # Exact polynomial even moment expansion, sixth moment from exact quadrature.
                m6=integ(lambda u:u**6*pdf(u,h),-2*h,2*h,[j*h for j in range(-2,3)])
                assert e==-h*h*C(2,s)/6-h**4*C(4,s)/80-m6*C(6,s)/720;interiors+=1
                # Uniform C4 envelope on the full shell (triangle on polynomial).
                M=sum(abs(v)*F(factorial(j),factorial(j-4))*max(abs(s-2*h),abs(s+2*h))**(j-4) for j,v in enumerate(coeff) if j>=4)
                assert abs(e+h*h*C(2,s)/6)<=M*h**4/80
                assert abs((4*err(s,h/2,a,Q)-e)/3)<=M*h**4/192;quartic+=1
    # Full finite atomic sum: keep all multiplicities, including cutoff atoms.
    a,Q,h=F(1,2),F(4),F(1,4)
    atoms=[(a-h,2),(a,3),(a+h,5),(F(2),7),(Q-h,11),(Q,13),(Q+h,17)]
    whole=integ(lambda q:C(1,q)*sum(m*(cdf(q-s,h)-(1 if s<=q else 0)) for s,m in atoms),a,Q,[s+j*h for s,m in atoms for j in range(-2,3)])
    assert whole==sum(m*(C(0,min(Q,max(a,s)))-avg(s,h,a,Q)) for s,m in atoms)
    # The original fifth-interior cap collapses to a Taylor-jet weight.
    jets=0
    def jet(q,s):return sum((-1)**k*C(k,q)*(q-s)**k/factorial(k) for k in range(5))
    # Correct jet ordering: C^(4) * z^4/24 - C^(3)*z^3/6 + ... + C.
    for a,Q,s in product([F(0),F(1,2)], [F(2),F(4)], [F(0),F(1,2),F(1),F(2),F(4),F(5)]):
        v=integ(lambda q:C(5,q)*pos(q-s)**4/24,a,Q,[s])
        expected=F(0) if s>=Q else jet(Q,s)-jet(max(a,s),s)
        assert v==expected;jets+=1
    print(f'PASS {moments} exact PDF moments + 4 third-tail moments; {cases} clipped shell transfers; {interiors} interior moment expansions; {quartic} fourth-order corrected controls; 1 complete weighted atomic sum; {jets} fifth-interior jet identities')
if __name__=='__main__':check()
