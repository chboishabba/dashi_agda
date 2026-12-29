#!/usr/bin/env python3
"""Independent finite arithmetic checks, not a decoder or proof-kernel run."""
from itertools import product

def main():
    checks = 0
    for q in (5, 7, 11, 17):
        h = q // 2
        def center(x):
            return (x + h) % q - h
        for a, b in product(range(q), repeat=2):
            d = center(a) + center(b) - center(a+b)
            assert d in (-q, 0, q)
            checks += 1
        for k in (1, 2, 3):
            for xs in product(range(q), repeat=k):
                C = sum(map(center, xs))
                for r in xs:
                    for t in (-h, 0, h):
                        a = center(r)
                        assert k*(a-t) == (k*a-C)+(C-k*t)
                        assert k*abs(a-t) <= abs(k*a-C)+abs(C-k*t)
                        checks += 2
        assert len({(center(a)+center(b), center(a))
                    for a,b in product(range(q), repeat=2)}) == q*q
        checks += 1
    print("PASS", checks, "assertions; independent synthetic arithmetic; no proof kernel")

if __name__ == "__main__":
    main()
