#!/usr/bin/env python3
"""Exact rational controls for generic interval and Taylor refinement bounds."""
from fractions import Fraction as F
from math import factorial
from random import Random


def tail(t, m):
    return 2*abs(t)**m/factorial(m)


def main():
    rng = Random(590)
    checks = widths = tails = 0
    for _ in range(1600):
        mass = F(rng.randrange(1,100),rng.randrange(1,20))
        s = mass*F(rng.randrange(101),100)
        radius = mass*F(rng.randrange(26),100)
        center = mass+radius*F(rng.randrange(-4,5),4)
        l,h = center-radius,center+radius
        assert mass/2 <= l <= mass <= h and l > 0
        lo = s-F(rng.randrange(20),20)
        hi = s+F(rng.randrange(20),20)
        bound = ((hi-lo)+(h-l))/l
        assert hi/l-lo/h <= bound
        assert lo/h <= s/mass <= hi/l
        checks += 3
        widths += 1
    for j in range(-48,49):
        t = F(j,7)
        m = max(1, (2*abs(t)).__ceil__())
        initial = tail(t,m)
        for k in range(33):
            assert abs(t)/(m+k+1) <= F(1,2)
            assert tail(t,m+k+1) == tail(t,m+k)*abs(t)/(m+k+1)
            assert tail(t,m+k) <= initial/2**k
            checks += 3
            tails += 1
    print(f'PASS {checks} exact assertions; {widths} mass-width fixtures; {tails} Taylor refinement steps')


if __name__ == '__main__':
    main()
