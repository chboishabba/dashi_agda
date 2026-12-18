from fractions import Fraction as Q
from itertools import product
import sympy as s

h, y = s.symbols('h y', real=True)
a = s.Rational(3,2) + s.I*(h-y)
b = -s.Rational(3,2) + s.I*(h-y)
assert s.simplify(a*b + s.Rational(9,4) + (y-h)**2) == 0
assert s.simplify(1/a - 1/b - 3/(s.Rational(9,4)+(y-h)**2)) == 0
heights = tuple(Q(i,2) for i in range(-4,5))
checks = 0
for masses in product(range(3), repeat=5):
    for shift in range(5):
        carrier = dict(zip(heights[shift:shift+5], masses))
        carrier = {r:m for r,m in carrier.items() if m}
        slots = [(r,i) for r,m in carrier.items() for i in range(m)]
        assert len(slots) == sum(carrier.values())
        assert sum(r*r+1 for r,i in slots) == sum(m*(r*r+1) for r,m in carrier.items())
        checks += 2
        for T in (Q(0),Q(1,2),Q(1),Q(3,2),Q(2)):
            U = min([T+1]+[abs(r) for r in carrier if T<abs(r)<=T+1])
            closed = sum(m for r,m in carrier.items() if abs(r)<=T)
            assert U>T
            for n in (0,1,7,20):
                u=T+(U-T)/Q(n+2)
                assert all(abs(r)!=u for r in carrier)
                assert sum(m for r,m in carrier.items() if -u<r<=u)==closed
                checks += 2
print('PASS symbolic identities=2, exact finite controls=',checks)
