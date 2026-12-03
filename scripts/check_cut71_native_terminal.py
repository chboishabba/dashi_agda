#!/usr/bin/env python3
"""Exact native path basis and terminal replay; not an Agda kernel run."""
from itertools import product
from fractions import Fraction as F
from math import prod
import check_cut71_native_operator as N

W = (2,3,1)


def weight(e):
    return prod(W[j] for j in N.C.flatten(e))


def main():
    resolution = terminal = 0
    for d in range(5):
        coords = list(product(range(3),repeat=d))
        sites = [N.radix(p) for p in coords]
        modes = [[N.mode(e,p) for p in sites] for e in sites]
        w = [weight(e) for e in sites]
        lam = [N.shell(e) for e in sites]
        # Full independent resolution of identity at small depths.
        if d <= 3:
            for i in range(len(sites)):
                for j in range(len(sites)):
                    assert sum(v[i]*a*v[j] for a,v in zip(w,modes)) == (6**d if i==j else 0)
                    resolution += 1
        # Arbitrary signed rational field with variable denominators.
        f = [F(sum((j+1)*x*x for j,x in enumerate(p))-3*sum(p)+1,2+sum(p)) for p in coords]
        h = [sum(a*b for a,b in zip(v,f)) for v in modes]
        fine = dict(zip((tuple(x-1 for x in p) for p in coords),f))
        for t in range(9):
            if t in (0,1,3,8):
                for i,p in enumerate(coords):
                    value = sum(v[i]*a*b*(3-s)**t for v,a,b,s in zip(modes,w,h,lam))
                    assert value == 6**d*fine[tuple(x-1 for x in p)]
                    terminal += 1
            if t != 8:
                fine = {p:3*x-N.G.laplace(fine.__getitem__,p) for p,x in fine.items()}
    print(f'PASS {resolution} scaled resolution entries; {terminal} terminal coordinate comparisons; rational fields, horizons 0,1,3,8')

if __name__=='__main__':
    main()
