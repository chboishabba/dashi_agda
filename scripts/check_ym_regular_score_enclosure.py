"""Diagnostic for the explicit SU(2) regular-score enclosure, not L5."""
import sympy as s
import numpy as np
from scipy.special import ive
from scipy.integrate import quad

k = s.symbols('k', positive=True)
y = 1 - s.Rational(3, 2)/k
assert s.simplify(1-y*y-3*y/k-s.diff(y,k)) == 3/(4*k*k)
k = np.geomspace(1e-3, 1e4, 10000)
m = ive(2,k)/ive(1,k)
assert np.all(m >= 1-1.5/k-1e-13)
assert np.all(1-m >= 1.5/k-1.125/k**2-1e-13)
cases = 0
for b in [.05,.1,.5,1,2.3,2.6,8,32,100,1000]:
    for r in np.linspace(3,6,31):
        R = -quad(lambda x:b*(1-ive(2,b*x)/ive(1,b*x)),r,6,epsabs=1e-11)[0]
        L = 1.5*np.log(r/6)
        U = L+9/(8*b)*(1/r-1/6)
        assert L-1e-10 <= R <= U+1e-10
        assert abs(R+(6-r)/4) <= (6-r)**2/24+(6-r)/(16*b)+1e-10
        cases += 1
print('PASS: symbolic Riccati identity, 10000 Bessel points,',cases,'quadrature and linear remainder cases; floating-point diagnostics')
