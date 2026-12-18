"""Exact rational certificates for BMOR sections 5.4 and 6.1–6.2.
The individual analytic majorants on pp.18–19 are inputs, not proved here.
"""
import sympy as S
from math import comb, factorial
Q = S.Rational
x, u = S.symbols('x u')

# Positive coefficients after a rational interval-to-ray substitution.
def positive(expr, a, b=None):
    num, den = S.fraction(S.cancel(expr))
    for p in (num, den):
        P = S.Poly(p, x)
        if b is None:
            cs = S.Poly(P.as_expr().subs(x, a+u), u).all_coeffs()
        else:
            # Bernstein coefficients on [a,b], up to positive factors.
            C = S.Poly(P.as_expr().subs(x, a+(b-a)*u),u)
            n = C.degree()
            cs = [sum(C.nth(j)*Q(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
        assert all(c > 0 for c in cs), (expr, a, b, cs)

eta = 18/(10+9*x)
for a,b,c,r in [
    (Q(1351,50),None,1+391/(74*x+683),Q(149,140)+769/(30*x+512)),
    (Q(299,50),Q(28),1+505/(111*x+430),Q(149,140)+747/(36*x+283))]:
    A=c-Q(1,2); sigma=c+A*A/r; delta=A-A*A/r
    common=[eta,Q(1,2)-eta,c-1-eta,r-(2*c-1),r-c,delta,Q(9,2)-delta]
    if b is None:
        common += [c-r+Q(1,2),1-2*c+r,c-1-eta,Q(8,100)-eta]
    else:
        common += [c-r+Q(3,2),r-c-Q(1,2)]
    for e in common: positive(e,a,b)
    print('parameter signs:',len(common),'interval',a,b)

# The residual in the final large-range sum of the displayed page-18/19 bounds.
A=(178*x*x+17909*x+80807)/(4*(128*x*x+9637*x+164296))
A+=(798*x*x+135589*x+80396)/(16*(32*x*x+3105*x+38735))
A+=(-1135*x*x-214796*x+149201)/(512*x*x+75117*x+496726)
A+=(-182*x*x-118430*x+79045)/(512*x*x+91562*x+599789)
A+=Q(635,1024)-9*(113745*x+25384532)/(64*(512*x*x+150141*x+7149852))
A+=Q(491,1024)-(3346893*x+33179656)/(512*(512*x*x+21113*x+208616))+Q(75,1024)
sl=Q(22737,100000)-Q(238413,2**20)-Q(1,2**20)-Q(1,2**22)
lg=2-Q(1365+529,1024)
assert sl>0 and lg>0

def log_lo(v):
    k=0
    while v>=2:
        v/=2; k+=1
    def core(w):
        t=(w-1)/(w+1)
        return 2*sum(t**(2*j+1)/Q(2*j+1) for j in range(12))
    return core(v)+k*core(Q(2))

# On each interval log(1+x) >= log_lo(1+a); preserve rational slope slack.
a=Q(1351,50); certificates=0
while a<1024:
    b=min(a*Q(5,4),Q(1024))
    positive(sl*x+lg*log_lo(1+a)-Q(1,2)-A,a,b)
    a=b; certificates+=1
positive(sl*x+lg*log_lo(1+a)-Q(1,2)-A,a)
print('PASS large-range final scalar envelope:',certificates,'bounded intervals and one infinite ray')
# The Backlund disk pair inequality, exact denominator identity.
a,b,c,r=S.symbols('a b c r')
assert S.expand(a*a-(a-b)*(a+c)-(a*(b-c)+b*c))==0
print('PASS pair denominator identity')
