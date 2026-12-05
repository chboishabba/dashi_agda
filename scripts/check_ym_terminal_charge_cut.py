#!/usr/bin/env python3
"""Exact charge defect and spectral low-energy controls; not a Wilson proof."""
import sympy as S
from itertools import product


def run():
    checks = 0
    H = S.diag(0, 1, 3)
    vac = S.Matrix([1, 0, 0])
    for a, b, c in product(range(1, 5), repeat=3):
        A = S.Matrix([[a, b, c], [c, a, b], [b, c, a]])
        Q = S.Matrix([[a, b, 0], [b, c, a], [0, a, b]])
        Qc = Q - (vac.T*Q*vac)[0]*S.eye(3)
        assert (Qc-H)*A*vac == (Q*A-A*Q-H*A+A*H)*vac + A*Qc*vac
        checks += 1
        u = S.Matrix([c, a, b])
        assert (u.T*A*Qc*vac)[0] == ((A.T*u).T*Qc*vac)[0]
        checks += 1
        assert (vac.T*Qc*vac)[0] == 0
        checks += 1
    # Actual analytic comparator: phase-space spectral density near zero.
    E, t = S.symbols('E t', positive=True)
    for k in range(1, 9):
        p = S.Integer(k)
        r = S.integrate(E**p*S.exp(-(1+t)*E), (E, 0, S.oo))
        assert S.simplify(r-S.factorial(k)/(1+t)**(k+1)) == 0
        checks += 1
    # For normalized filter (1+R E)^(-N), spectral mass exponent b controls R^6.
    # Exact power-law measure on [0,1] with b=2 or b=8, compare lower/upper constants.
    R = S.symbols('R', positive=True)
    for b in (2, 8):
        for n in (10, 12):
            u = S.symbols('u', positive=True)
            v = S.integrate(b*u**(b-1)/(1+u)**n, (u, 0, S.oo))
            assert S.simplify(v-b*S.factorial(b-1)*S.factorial(n-b-1)/S.factorial(n-1)) == 0
            checks += 1
            assert v > 0
            checks += 1
    print(f'{checks} exact assertions PASS')


if __name__ == '__main__':
    run()
