#!/usr/bin/env python3
"""Public exact normalized DFT in K[t]/(t^2-1/q), K=Q[z]/Phi_q.
The formal extension need not be a field or embed faithfully in C.
This exercises both normalized matrix orders, not a kernel proof.
"""
from sympy import Poly, QQ, Symbol, cyclotomic_poly

z = Symbol('z')
checks = pairs = 0
for q in range(1, 13):
    p = Poly(cyclotomic_poly(q, z), z, domain=QQ)
    zero, one = (Poly(x, z, domain=QQ) for x in (0, 1))
    powers = [Poly(z**k, z, domain=QQ).rem(p) for k in range(q)]
    def mul_base(a, b):
        return (a*b).rem(p)
    def add(a, b):
        return a[0]+b[0], a[1]+b[1]
    def mul(a, b):
        x, y = a
        u, v = b
        return (mul_base(x, u)+mul_base(y, v).mul_ground(QQ(1, q)),
                mul_base(x, v)+mul_base(y, u))
    def star_base(a):
        return sum((powers[-int(k[0]) % q].mul_ground(c)
                    for k, c in a.terms()), zero)
    def star(a):
        return star_base(a[0]), star_base(a[1])
    O, I, alpha = (zero, zero), (one, zero), (zero, one)
    assert mul(alpha, alpha) == (one.mul_ground(QQ(1, q)), zero)
    assert star(alpha) == alpha
    checks += 2
    F = [[mul(alpha, (powers[(i*j) % q], zero)) for j in range(q)] for i in range(q)]
    G = [[star(F[j][i]) for j in range(q)] for i in range(q)]
    for i in range(q):
        for j in range(q):
            for A, B in ((G, F), (F, G)):
                s = O
                for k in range(q):
                    s = add(s, mul(A[i][k], B[k][j]))
                assert s == (I if i == j else O)
                checks += 1
            pairs += 1
    for d in range(1, q):
        r = (powers[d], zero)
        w = ((powers[d]-one).invert(p), zero)
        assert mul(w, r) == add(w, I)
        checks += 1
    if q == 4:
        # The formal quadratic algebra is split at Q=4: alpha and 1/2
        # are different formal elements with identical positive-root evaluation.
        a = (one.mul_ground(QQ(-1, 2)), one)
        b = (one.mul_ground(QQ(1, 2)), one)
        assert a != O and b != O and mul(a, b) == O
        checks += 1
print(f'PASS {checks} exact assertions, {pairs} ordered pairs, Q=1..12')
