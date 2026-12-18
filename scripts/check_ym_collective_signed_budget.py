from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(98010)
checks = 0
# Correlated finite laws; signed reweighting products, arbitrary subsets.
for n in range(1, 9):
    for _ in range(20):
        rows = [[Q(rng.randrange(-4, 9), 10) for j in range(n)] for i in range(7)]
        weights = [rng.randrange(1, 15) for row in rows]
        z = sum(weights)
        def mean(xs):
            return sum((Q(w, z)*x for w, x in zip(weights, xs)), Q(0))
        def prod(xs):
            p = Q(1)
            for x in xs:
                p *= x
            return p
        signed = mean([prod(1+x for x in row) for row in rows])
        absolute = mean([prod(1+abs(x) for x in row) for row in rows])
        expanded = sum((mean([prod(row[j] for j in range(n) if mask[j]) for row in rows]) for mask in product((0, 1), repeat=n)), Q(0))
        assert signed == expanded
        assert abs(signed-1) <= absolute-1
        assert mean([abs(prod(1+x for x in row)-1) for row in rows]) <= absolute-1
        checks += 3
        X = [Q(rng.randrange(-10, 11), 10) for row in rows]
        tilted = mean([x*prod(1+u for u in row) for x, row in zip(X, rows)])/signed
        assert abs(tilted-mean(X)) <= 2*(absolute-1)/signed
        checks += 1
# All-factor weighted splitting on finite graph balls (cycle with chords).
for n in (9, 17, 33):
    for _ in range(40):
        L = [rng.randrange(1, 25) for i in range(n)]
        A = list(range(rng.randrange(1,n+1)))
        T = rng.randrange(2, 13)
        for p in (1,2,3):
            W = lambda i,j: Q(1, 2**min((i-j)%n,(j-i)%n))
            total = sum(W(i,j)*L[j]**p for i in A for j in range(n))
            tail = sum(W(i,j)*L[j]**p for i in A for j in range(n) if L[j]>T)
            assert total <= 3*len(A)*T**p+tail
            checks += 1
print(checks, 'exact correlated product and weighted splitting controls PASS')
