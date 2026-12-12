"""Exact parameter and Gamma aggregate certificates for BMOR Section 6.
Uses actual defect bound and Prop 3.2 numerical replay, not E monotonicity.
"""
import sympy as S
from math import comb
Q=S.Rational
x,u=S.symbols('x u')
def positive(e,a,b=None):
    for p in S.fraction(S.cancel(e)):
        if b is None:
            cs=S.Poly(p.subs(x,a+u),u).all_coeffs()
        else:
            P=S.Poly(p.subs(x,a+(b-a)*u),u);n=P.degree()
            cs=[sum(P.nth(j)*Q(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
        assert all(v>0 for v in cs),(e,a,b,cs)
for a,b,c,r,D in [(Q(1351,50),None,1+391/(74*x+683),Q(149,140)+769/(30*x+512),Q(2,5)),(Q(299,50),Q(28),1+505/(111*x+430),Q(149,140)+747/(36*x+283),Q(5,8))]:
    d=c-Q(1,2)-(c-Q(1,2))**2/r
    positive(d-Q(1,4),a,b)
    positive(D-d,a,b)
for a in (0,1):
    cap=Q(2-a,50)/x+((640+216*a)*Q(2,5)-112-39*a)/(1536*(3*x+3*a-1))
    positive(1/(14*(x-Q(1,5)))-cap,Q(5,7))
print('PASS four delta-domain bounds and both parity large-range aggregate bounds')
