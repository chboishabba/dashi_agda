#!/usr/bin/env python3
"""Exact public polynomial, interval, and local linear-map fixtures; not kernel acceptance."""
from fractions import Fraction as F
from random import Random
from sympy import Poly, QQ, Symbol, cyclotomic_poly


def trim(a):
    while a and a[0] == 0:
        a = a[1:]
    return a


def add(a, b):
    return trim([x+y for x, y in zip([F(0)]*max(0, len(b)-len(a))+a,
                                     [F(0)]*max(0, len(a)-len(b))+b)])


def ev(a, x):
    v = F(0)
    for c in a:
        v = v*x+c
    return v


def divide(p, a, points):
    q, r = [], trim(a)
    fuel = len(a)+1
    transitions = 0
    checks = 0
    while r and len(r) >= len(p):
        assert fuel > 0
        k = len(r)-len(p)
        c = r[0]
        q1 = add(q, [c]+[F(0)]*k)
        r1 = add(r, [-c*x for x in p]+[F(0)]*k)
        assert len(r1) < len(r)
        checks += 2
        for x in points:
            assert ev(p,x)*ev(q1,x)+ev(r1,x) == ev(p,x)*ev(q,x)+ev(r,x)
            checks += 1
        q,r = q1,r1
        fuel -= 1
        transitions += 1
    assert len(r) < len(p)
    checks += 1
    for x in points:
        assert ev(p,x)*ev(q,x)+ev(r,x)==ev(a,x)
        checks += 1
    return q,r,transitions,checks


def main():
    rng = Random(47)
    x = Symbol('x')
    checks = transitions = 0
    points = [F(-2),F(-1,2),F(0),F(2,3),F(3)]
    for n in range(1,33):
        p0 = Poly(cyclotomic_poly(n,x),x,domain=QQ)
        p = [F(v) for v in p0.all_coeffs()]
        for _ in range(8):
            a = [F(rng.randint(-3,3),rng.randint(1,4)) for _ in range(2*len(p)+1)]
            q,r,t,c = divide(p,a,points)
            oracle = Poly.from_list(a,x,domain=QQ).div(p0)
            assert q == trim([F(v) for v in oracle[0].all_coeffs()])
            assert r == trim([F(v) for v in oracle[1].all_coeffs()])
            checks += c+2
            transitions += t
    # Exact boundary comparisons for sqrt(2)/2, without floating point.
    # A cell is refused only if it straddles the interior boundary.
    intervals = 0
    for b in range(1,13):
        d=2**b
        left=right=refused=0
        for k in range(d):
            if 2*(k+1)**2 <= d*d:
                left+=1
            elif 2*k*k >= d*d:
                right+=1
            else:
                refused+=1
        assert left+right+refused==d
        assert refused==1
        assert 2*left**2<=d*d<2*(left+1)**2
        checks+=3
        intervals+=1
    # Independent local row action vs dense matrices; untouched rows unchanged.
    traces=0
    for n in range(2,10):
        for width in (1,3):
            for g in range(9):
                original=[[F(rng.randint(-3,3)) for _ in range(width)] for _ in range(n)]
                table=[r[:] for r in original]
                dense=[r[:] for r in original]
                touched=set()
                for _ in range(g):
                    i,j=rng.sample(range(n),2)
                    touched.update((i,j))
                    a,b,c,d=F(3,5),F(4,5),F(-4,5),F(3,5)
                    u,v=table[i][:],table[j][:]
                    table[i]=[a*s+b*t for s,t in zip(u,v)]
                    table[j]=[c*s+d*t for s,t in zip(u,v)]
                    mat=[[F(int(k==l)) for l in range(n)] for k in range(n)]
                    mat[i][i],mat[i][j],mat[j][i],mat[j][j]=a,b,c,d
                    dense=[[sum(mat[k][l]*dense[l][z] for l in range(n)) for z in range(width)] for k in range(n)]
                    assert dense==table
                    checks+=1
                assert len(touched)<=2*g
                assert all(table[i]==original[i] for i in range(n) if i not in touched)
                assert sum(table[i]!=original[i] for i in range(n))<=2*g
                checks+=3
                traces+=1
    print(f'PASS {checks} assertions; 256 divisions; {transitions} division steps; {intervals} irrational boundary grids; {traces} local traces')


if __name__=='__main__':
    main()
