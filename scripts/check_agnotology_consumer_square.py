#!/usr/bin/env python3
"""Independent finite countercontrols; NOT Agda checking or empirical evidence."""
from itertools import product

W = range(4)
count = (2, 2, 2, 2)
roots = (1, 2, 1, 1)
perceived = (True,) * 4
truth = (True, True, False, True)

def sufficient(o, q):
    return all(o[x] != o[y] or q[x] == q[y] for x, y in product(W, repeat=2))

def main():
    assert not sufficient(count, roots)
    assert not sufficient(perceived, truth)
    paired = tuple(zip(count, roots))
    assert sufficient(paired, roots)
    assert not sufficient(paired, truth)
    checks = 0
    for chart in product(range(3), repeat=3):
        assert not sufficient(tuple(chart[x] for x in count), roots)
        checks += 1
    for o, q, c in product(product(range(2), repeat=4),
                           product(range(2), repeat=4),
                           product(range(2), repeat=2)):
        coarse = tuple(c[x] for x in o)
        if sufficient(coarse, q):
            assert sufficient(o, q)
        if sufficient(o, q) and not sufficient(coarse, q):
            assert any(coarse[x] == coarse[y] and q[x] != q[y]
                       and o[x] != o[y] for x, y in product(W, repeat=2))
        checks += 1
    print(f"PASS: {checks} exhaustive rechart/square cases; four direct fixture assertions")

if __name__ == "__main__":
    main()
