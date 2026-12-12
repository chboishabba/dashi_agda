#!/usr/bin/env python3
"""Independent centered modular carry/path arithmetic; no cryptographic decoder."""
from itertools import product

def main():
    checks = 0
    different_paths = 0
    for q in (5, 7, 11, 17):
        h = q // 2
        def center(a):
            return (a + h) % q - h
        def join(a, b):
            r = center(a + b)
            w = (a + b - r) // q
            assert w in (-1, 0, 1) and a + b == r + q*w
            return r, w
        for a, b, c in product(range(-h, h+1), repeat=3):
            x, u = join(a, b)
            l, v = join(x, c)
            y, s = join(b, c)
            r, t = join(a, y)
            assert l == r
            assert u+v == s+t
            assert a+b+c == l+q*(u+v)
            assert a+b+c+3*h + q*(max(-u,0)+max(-v,0)) == l+h+2*h+q*(max(u,0)+max(v,0))
            checks += 4
            different_paths += (u, v) != (s, t)
    print("PASS", checks, "triple assertions;", different_paths, "distinct carry sequences on different bracketings")

if __name__ == "__main__":
    main()
