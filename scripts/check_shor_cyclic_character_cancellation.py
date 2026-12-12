#!/usr/bin/env python3
"""Public finite DFT checks in exact Q[z]/Phi_q; no cryptographic inputs.

Normalization is checked at alpha^2 = 1/q, not a constructed scalar alpha.
This independently exercises the algebraic premises, not the Agda kernel.
"""
from sympy import Poly, QQ, Symbol, cyclotomic_poly

z = Symbol('z')
checks = 0
pairs = 0
ratios = 0
for q in range(1, 25):
    modulus = Poly(cyclotomic_poly(q, z), z, domain=QQ)
    one = Poly(1, z, domain=QQ)
    zero = Poly(0, z, domain=QQ)
    powers = [Poly(z**k, z, domain=QQ).rem(modulus) for k in range(q)]
    def power(k):
        return powers[k % q]
    def mul(a, b):
        return (a * b).rem(modulus)
    for d in range(q):
        r = power(d)
        terms = [power(d*k) for k in range(q)]
        total = sum(terms, zero)
        assert power(d*q) == one
        assert mul(r, terms[-1]) == one
        assert mul(r, total) == total
        assert sum(terms[1:] + terms[:1], zero) == total
        checks += 4
        if d:
            w = (r-one).invert(modulus)
            assert mul(w, r) == w+one
            assert total == zero
            checks += 2
        else:
            assert total == q*one
            assert total.mul_ground(QQ(1, q)) == one
            checks += 2
        ratios += 1
    for i in range(q):
        for j in range(q):
            left = sum((mul(power(-i*k), power(k*j)) for k in range(q)), zero)
            right = sum((mul(power(i*k), power(-k*j)) for k in range(q)), zero)
            expected = one if i == j else zero
            assert left.mul_ground(QQ(1, q)) == expected
            assert right.mul_ground(QQ(1, q)) == expected
            checks += 2
            pairs += 1
# Nonprimitive C4 root: character closure alone does not imply orthogonality.
assert sum((-1)**(2*k) for k in range(4)) == 4
checks += 1
print(f'PASS {checks} exact assertions; {ratios} ratios; {pairs} ordered pairs; Q=1..24')
