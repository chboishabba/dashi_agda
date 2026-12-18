"""Exact reference for P.80; finite comparators, not Wilson integration."""
from fractions import Fraction as F
from itertools import combinations, product
import sympy as sp


def check():
    nchecks = 0
    # Overlapping patches: one selected normalized witness per distinct root.
    # Both choices at a root can share a fine plaquette; adjacent roots overlap.
    rows = (((F(1), 0, 0), (F(1, 2), F(1, 2), 0)),
            ((0, F(1), 0), (0, F(3, 4), F(1, 4))),
            ((0, 0, F(1)), (0, 0, F(1, 2))))
    # p1 belongs to roots 0,1; p2 belongs to roots 1,2. D=2.
    D, K, u = 2, F(2), 8
    masks = list(product((0, 8), repeat=3))
    prob = [F(1, 256)**sum(x != 0 for x in mask)
            * F(255, 256)**sum(x == 0 for x in mask) for mask in masks]
    assert sum(prob) == 1
    for size in range(1, 4):
        for roots in combinations(range(3), size):
            # all-set moment bound for the original fixture
            for chosen in product((0, 1), repeat=size):
                selected = [rows[r][j] for r, j in zip(roots, chosen)]
                weights = [sum((row[p] for row in selected), F(0))/D for p in range(3)]
                assert all(0 <= w <= 1 for w in weights); nchecks += 1
                assert sum(weights) <= F(size, D); nchecks += 1
                moment = F(0); event = F(0)
                for x, px in zip(masks, prob):
                    defects = [sum(w*y for w, y in zip(row, x)) for row in selected]
                    charge = sum(w*y for w, y in zip(weights, x))
                    assert sum(defects) == D*charge; nchecks += 1
                    assert charge.denominator == 1; nchecks += 1
                    moment += px * 2**int(charge)
                    if all(v >= u for v in defects):
                        assert charge >= F(u*size, D); nchecks += 1
                        event += px
                assert moment**D <= K**size; nchecks += 1
                assert event**D <= K**size / 2**(u*size); nchecks += 1
            def bad(x, r):
                return any(sum(w*y for w,y in zip(row,x)) >= u for row in rows[r])
            event = sum(px for x,px in zip(masks,prob) if all(bad(x,r) for r in roots))
            # Two choices per root; raise inequality to D to avoid irrational powers.
            assert event**D <= 2**(D*size)*K**size / 2**(u*size); nchecks += 1
            for coupling in ('independent','identical','reversed'):
                pair = [(x,y,px*py if coupling=='independent' else
                         px if y==(x if coupling=='identical' else x[::-1]) else F(0))
                        for x,px in zip(masks,prob) for y,py in zip(masks,prob)]
                joint = sum(w for x,y,w in pair if all(bad(x,r) or bad(y,r) for r in roots))
                assert joint**(2*D) <= 2**(3*D*size)*K**size / 2**(u*size); nchecks += 1
    # All-set moment input, checked independently of the generated rows.
    for s in range(4):
        for A in combinations(range(3),s):
            assert sum(px*2**sum(x[i] for i in A) for x,px in zip(masks,prob)) <= K**s; nchecks += 1
    # Ring identity used by the formal row-charge receiver.
    a,b,c,d,x,y=sp.symbols('a b c d x y')
    assert sp.expand((a*x+b*y)+(c*x+d*y)-((a+c)*x+(b+d)*y)) == 0; nchecks += 1
    # Negative control: counting two labels at each root instead of one breaks D=2.
    duplicate=[row for root in rows for row in root]
    assert max(sum(row[p] for row in duplicate) for p in range(3)) > D; nchecks += 1
    print(f'{nchecks} exact finite checks PASS')

if __name__ == '__main__':
    check()
