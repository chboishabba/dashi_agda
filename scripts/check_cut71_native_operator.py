#!/usr/bin/env python3
"""Independent public radix path operator and product eigenmode regression.
This models the Agda definitions; it is not extracted or kernel-checked code.
"""
from itertools import product
from fractions import Fraction as F
from math import prod
import check_cut70_native_path_chart as C
import check_hyperfabric_27_729_19683_refinement as G

ROWS = ((1,1,1),(1,0,-1),(1,-2,1))
EIG = (0,1,3)


def axis_neighbours(a):
    return ((1,), (0,2), (1,))[a]


def stencil(f,p):
    if not p:
        return 0
    parent,a=p
    return stencil(lambda q:f((q,a)),parent) + sum(
        f(p)-f((parent,b)) for b in axis_neighbours(a))


def graph(f,p):
    return sum(f(p)-f(q) for q in C.native_neighbours(p))


def mode(e,p):
    if not e:
        return 1
    u,j=e; v,a=p
    return mode(u,v)*ROWS[j][a]


def shell(e):
    if not e:
        return 0
    u,j=e
    return shell(u)+EIG[j]


def radix(q):
    return C.to_radix(tuple(C.DIGITS[x] for x in q))


def main():
    count=0; eigenchecks=0; edges=0
    for d in (0,1,3,6,9):
        # Nonseparable, signed rational field. The denominator varies.
        def field(q):
            return F(sum((i+1)*x*x for i,x in enumerate(q)) - 3*sum(q) + (q[0]*q[-1] if q else 0), 2+sum(x*x for x in q))
        def native(p):
            return field(tuple(x-1 for x in C.flatten(p)))
        for q in product(range(3),repeat=d):
            p=radix(q); x=tuple(v-1 for v in q)
            expected=G.laplace(field,x)
            assert stencil(native,p)==expected==graph(native,p)
            neighbours=list(C.native_neighbours(p))
            assert len(neighbours)==len(set(neighbours))
            edges+=len(neighbours); count+=1
        # Exhaust all eigenmode/site combinations through d=3;
        # selected mode and site combinations for d=6,9.
        ms=list(product(range(3),repeat=d)) if d<=3 else [(0,)*d,(1,)*d,(2,)*d,tuple(i%3 for i in range(d))]
        ps=list(product(range(3),repeat=d)) if d<=3 else [(0,)*d,(1,)*d,(2,)*d,tuple(i%3 for i in range(d))]
        for e0 in ms:
            e=radix(e0)
            for p0 in ps:
                p=radix(p0); f=lambda q:mode(e,q)
                value=f(p); ell=shell(e)
                assert stencil(f,p)==ell*value==graph(f,p)
                assert 3*value-stencil(f,p)==(3-ell)*value
                eigenchecks+=1
        print(f'd={d}: {3**d} original stencil comparisons')
    assert [stencil(lambda p:mode(radix((1,)),p),radix((i,))) for i in range(3)]==[1,0,-1]
    assert stencil(lambda p: int(C.flatten(p)==(2,)),radix((0,)))==0
    print(f'PASS {count} rational field sites; {edges} duplicate-free directed incidences; {eigenchecks} product eigenmode/shift checks; no-wrap control')


if __name__=='__main__':
    main()
