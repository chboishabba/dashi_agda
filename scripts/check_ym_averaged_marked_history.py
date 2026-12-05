#!/usr/bin/env python3
"""Exact geometric and conditional-source controls; not Wilson integration."""
from fractions import Fraction as Q
from itertools import product
import sympy as s


def run():
    checks = 0
    for L in (1, 2, 4, 8, 16):
        for mu in range(4):
            # One terminal bond at the identity, fixed all auxiliary fields.
            sheet = {x for x in product(range(L), repeat=4) if x[mu] == L-1}
            assert len(sheet) == L**3
            checks += 1
            count = 0
            for nu in range(4):
                if nu == mu:
                    continue
                # Each sheet link contributes to the two incident faces;
                # opposite translated sheet contributions cancel exactly.
                shift = {tuple((a-(i==nu)) % (2*L) for i,a in enumerate(x)) for x in sheet}
                count += len(sheet ^ shift)
            assert count == 6*L**2
            checks += 1
    t,z = s.symbols('t z')
    for a,b,c,d in product(range(1,4), repeat=4):
        mass = [Q(a),Q(b),Q(c),Q(d)]
        x = [0,1,2,3]; y = [2,1,3,0]
        for ids in ([0,1,2,3],[0,2],[1,3],[0],[3]):
            den = sum(mass[i] for i in ids)
            ex = lambda f: sum(mass[i]*f(i) for i in ids)/den
            u = -t*ex(lambda i:x[i])-z*ex(lambda i:y[i])+t*z*ex(lambda i:x[i]*y[i])
            ajet = s.Poly(s.expand(-u+u*u/2),t,z)
            assert ajet.coeff_monomial(t)==ex(lambda i:x[i])
            assert ajet.coeff_monomial(z)==ex(lambda i:y[i])
            assert ajet.coeff_monomial(t*z)==ex(lambda i:x[i])*ex(lambda i:y[i])-ex(lambda i:x[i]*y[i])
            checks += 3
    # Independent signs become maximally correlated conditional on parity.
    signs = list(product((-1,1), repeat=2))
    assert sum(a*b for a,b in signs)==0
    checks += 1
    for parity in (-1,1):
        block = [(a,b) for a,b in signs if a*b==parity]
        assert sum(a for a,b in block)==sum(b for a,b in block)==0
        assert abs(Q(sum(a*b for a,b in block),len(block)))==1
        checks += 2
    print(f'{checks} exact assertions PASS')

if __name__ == '__main__':
    run()
