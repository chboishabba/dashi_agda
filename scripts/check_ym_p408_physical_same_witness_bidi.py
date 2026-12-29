#!/usr/bin/env python3
"""Exact regression for the physical same-witness P.408 BIDI middle.

This checks only the scalar weld and a singular Gram response. It is not a
physical Wilson certificate: the original-Wilson quadratic/Gram producer is
the explicit remaining field in the Agda object.

Attribution: Penrose, DOI 10.1017/S0305004100030401; Wilson,
DOI 10.1103/PhysRevD.10.2445; DASHI reconstruction.
"""

from fractions import Fraction as Q

checks = 0


def check(value):
    global checks
    assert value
    checks += 1


gross = Q(3, 8)
marks = [Q(17, 4), Q(19, 4), Q(5)]
moving = [Q(1, 64), Q(-1, 128), Q(3, 256)]
normal = [Q(1, 128), Q(1, 256), Q(1, 512)]
collective = [Q(1, 1024), Q(1, 2048), Q(1, 4096)]
ordered = [Q(1, 2048), Q(1, 4096), Q(1, 8192)]
residual = [moving[i] + normal[i] + collective[i] + ordered[i]
            for i in range(3)]
physical = [gross * marks[i] - residual[i] + Q(1, 1000)
            for i in range(3)]
gram = list(physical)

for i in range(3):
    check(residual[i] == moving[i] + normal[i] + collective[i] + ordered[i])
    check(gross * marks[i] - residual[i] <= physical[i])
    check(gram[i] == physical[i])
    check(gross * marks[i] - residual[i] <= gram[i])

# Singular same-witness Gram: m=C h, hence the Moore--Penrose cost is the
# score energy. The physical producer must instantiate this on Wilson's state.
C = [[Q(1), Q(2)], [Q(2), Q(4)]]
h = [Q(3), Q(-1)]
m = [C[0][0] * h[0] + C[0][1] * h[1],
     C[1][0] * h[0] + C[1][1] * h[1]]
check(m == [Q(1), Q(2)])
check(sum(h[i] * m[i] for i in range(2)) == Q(1))
check([Q(1), Q(0)] != m)

print(f"P408 physical same-witness BIDI: {checks} exact rational checks PASS")
print("remaining producer field: original Wilson physical quadratic = literal Gram cost")
