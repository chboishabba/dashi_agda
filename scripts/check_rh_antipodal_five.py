"""Exact rational antipodal-five and signed cap controls.
Synthetic atomic+density measures, not zeta zero evaluations.
"""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product
import sympy as sp

ATOMS = [(F(-7,2),2),(F(-1),1),(F(0),3),(F(1,2),2),(F(2),1),(F(7,2),2)]
MU = F(3,2)
def pos(x): return max(F(0),x)
def cap(s,a,Q): return pos(Q-max(a,s))**4/24
def cdf(x,h): return sum((-1)**j*comb(4,j)*pos(x+(2-j)*h)**4 for j in range(5))/(24*h**4)
def five(f,q,h): return sum(w*f(q+j*h) for j,w in zip(range(-2,3),(1,-4,6,-4,1)))
def discrepancy(t,r,q):
    return r**4*(sum(m for g,m in ATOMS if t-r*q<g<=t+r*q)-2*MU*r*q)
def exact_integral(f,a,b,breaks,deg):
    if b<a:return -exact_integral(f,b,a,breaks,deg)
    # exact Newton-Cotes on interior nodes, no endpoint atom sampling
    xs=sorted({a,b,*[z for z in breaks if a<z<b]})
    nodes,weights=RULES[deg]
    return sum((R-L)*sum(w*f(L+(R-L)*v) for v,w in zip(nodes,weights)) for L,R in zip(xs,xs[1:]))
RULES={}
x=sp.symbols('x')
for d in (4,8):
    nodes=[F(j,d+2) for j in range(1,d+2)]
    weights=[F(sp.integrate(sp.expand(sp.prod((x-sp.Rational(b))/(sp.Rational(a)-sp.Rational(b)) for j,b in enumerate(nodes) if i!=j)),(x,0,1))) for i,a in enumerate(nodes)]
    assert all(sum(w*a**k for w,a in zip(weights,nodes))==F(1,k+1) for k in range(d+1))
    RULES[d]=(nodes,weights)
def primitive(t,r,q,a=F(0)):
    return r**4*(sum(m*cap(abs(g-t)/r,a,q) for g,m in ATOMS)-2*MU*r*((q-a)**4*a/24+(q-a)**5/120)) if q>=a else F(0)
def check():
    q,h,c1,c3=sp.symbols('q h c1 c3'); G=lambda v:c3*v+c1*v**3/6
    assert sp.expand(five(G,q,h))==0
    assert sp.expand(five(lambda v:v**4/24,q,h)-h**4)==0
    assert sp.expand((G(2*h)-2*G(h))-c1*h**3)==0
    assert sp.expand((8*G(h)-G(2*h))-6*c3*h)==0
    bounds=reflection=monotone=0
    for h in (F(1,8),F(1,2),F(1),F(3,2)):
        xs=[h*F(i,16) for i in range(-48,49)]; last=F(0)
        for x in xs:
            y=cdf(x,h);assert 0<=y<=1;bounds+=1
            assert cdf(-x,h)==1-y;reflection+=1
            assert y>=last;last=y;monotone+=1
            if x<=-2*h:assert y==0
            if x>=2*h:assert y==1
    caps=stencils=exact_band=pairings=0
    for t,r in product((F(0),F(1,2),F(2),F(3)),(F(1,2),F(1),F(3,2))):
        br=[abs(g-t)/r for g,m in ATOMS]
        for a,Q in product((F(0),F(1,4),F(1)),(F(1),F(2),F(3),F(4))):
            if Q<a:continue
            # Layer cake on original half-open windows versus weighted atom cap + exact smooth density.
            val=exact_integral(lambda v:(Q-v)**3/6*discrepancy(t,r,v),a,Q,br,4)
            assert val==primitive(t,r,Q,a);caps+=1
        for h,q0 in product((F(1,8),F(1,4),F(1,2)),(F(1),F(3,2),F(2),F(3))):
            assert q0>=2*h
            p=lambda v:primitive(t,r,v)
            st=five(p,q0,h)/h**4
            # For constant density, the even box kernel preserves the linear cumulative main term.
            target=r**4*(sum(m*cdf(q0-abs(g-t)/r,h) for g,m in ATOMS)-2*MU*r*q0)
            assert st==target;stencils+=1
            # Difference from the half-open count is confined to transition shell.
            shell=r**4*sum(m for g,m in ATOMS if abs(abs(g-t)/r-q0)<=2*h)
            assert abs(st-discrepancy(t,r,q0))<=shell;exact_band+=1
        # Complete signed fifth-interior with actual cap primitive on finite polynomial wave fixture.
        for a,Q in ((F(1,4),F(2)),(F(1),F(3))):
            def C(k,v):
                return sum(F(c)*F(factorial(n),factorial(n-k))*v**(n-k) for n,c in [(0,1),(1,2),(2,-1),(4,F(1,7)),(6,F(1,11))] if n>=k)
            # Use direct four signed endpoint coefficients for primitive derivatives.
            def P(k,v):
                return r**4*(sum(m*pos(v-abs(g-t)/r)**k/factorial(k) for g,m in ATOMS)-2*MU*r*v**(k+1)/factorial(k+1))
            U=lambda v:sum((-1)**(k-1)*C(k,v)*P(k,v) for k in range(1,5))
            outer=exact_integral(lambda v:C(1,v)*discrepancy(t,r,v),a,Q,br,8)
            fifth=exact_integral(lambda v:C(5,v)*primitive(t,r,v),a,Q,br,8)
            assert outer==U(Q)-U(a)+fifth;pairings+=1
    # Original best local inequality cannot be strict on line.
    slack=0
    for L,B,I in product((F(-4),F(0),F(3)),(F(0),F(1,4),F(9)),(F(-2),F(0),F(5))):
        best=L+B;far=I-L
        assert not far<I-best;slack+=1
    print(f'PASS 4 symbolic stencil/reopening identities; {bounds} CDF bounds; {reflection} antipodal reflections; {monotone} monotonicity checks; {caps} exact cap pairings; {stencils} exact weighted five-stencils; {exact_band} shell budgets; {pairings} signed fifth-interior pairings; {slack} on-line slack controls')
if __name__=='__main__':check()
