"""Johl Brown / DASHI. Exact finite polynomial certificate for the .65 kernel.
No improper integration or floating-point arithmetic.
The arctan lower/upper bounds come from integrating the finite geometric
identities 1-t^2 <= 1/(1+t^2) <= 1-t^2+t^4 for t>=0.
"""
import sympy as sp
from fractions import Fraction as F
u=sp.symbols('u'); R=sp.Rational
r=R(10,13); c=R(804,1000); p=R(7,11); P=R(637,1000)
# pi<22/7 and pi>3.14 imply the following directions for 2/pi.
assert p==2/R(22,7) and P>2/R('3.14')
polys={
    'small':sp.expand((r*r+u)*(c+p*(1-u/3)*(1+u))**2-(1+u)**2),
    'large':sp.expand(c-P*(1+u*u)*(1-u*u/3+u**4/5)+u*(1+u*u)/5),
    'sqrt_chord':sp.expand((1+r*r*u)*(1-u/5)**2-1),
}
for name,f in polys.items():
    n=int(sp.degree(f,u)); a=[f.coeff(u,i) for i in range(n+1)]
    b=[sum(a[j]*sp.binomial(i,j)/sp.binomial(n,j) for j in range(i+1)) for i in range(n+1)]
    assert all(v>=0 for v in b)
    assert sp.expand(f-sum(b[i]*sp.binomial(n,i)*u**i*(1-u)**(n-i) for i in range(n+1)))==0
    # Emit the exact coefficients in the power-product basis used in Lean.
    print(name,'degree=',n,'coefficients=',[str(v*sp.binomial(n,i)) for i,v in enumerate(b)])
# Rational count constant proof, independent of the interval backend.
e=F('.022'); lo=F('3.14'); hi=F(22,7)
assert 4/(1-e/2)<5
assert (hi+2)/(lo*(lo-2*e))<F('.54')
assert (6*(1+e)+hi/2*e*(1+F('1.5')*e))/(lo-2*e)<F('2.1')
print('PASS polynomials=3 nonnegative_coefficients=17 exact_count_constants=3')
