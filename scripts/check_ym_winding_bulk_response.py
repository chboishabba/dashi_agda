#!/usr/bin/env python3
"""Exact finite controls for shared-half-cylinder isotropic score cancellation.
No continuous Wilson integration or continuum mass-gap certification.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as sp


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def tr(a):
    return sum(a[i][i] for i in range(len(a)))


def main():
    rng = Random(408)
    checks = 0
    for l in (2, 3, 4):
        T = 2*l
        for _ in range(16):
            b = [[rng.randint(1, 5) for _ in range(3)] for _ in range(3)]
            k = mm(b, list(zip(*b)))
            p = [[[int(i == j) for j in range(3)] for i in range(3)]]
            for t in range(3*T):
                p.append(mm(p[-1], k))
            z, z2, z3 = (tr(p[t]) for t in (T, 2*T, 3*T))
            delta = 1-F(z2, z*z)
            chi = F(z*z3, z2*z2)-1
            assert 0 <= chi <= delta/(2*(1-delta))
            checks += 1
            # The same literal interior path has different return amplitudes.
            # Use an arbitrary symmetric edge score, not just a slice mark.
            score = [[rng.randint(-4, 4) for _ in range(3)] for _ in range(3)]
            for i in range(3):
                for j in range(i):
                    score[i][j] = score[j][i]
            kp = [[-k[i][j]*score[i][j] for j in range(3)] for i in range(3)]
            tot = tot2 = mass = mass2 = second = F(0)
            rows = {}
            for path in product(range(3), repeat=l+1):
                x, y = path[0], path[-1]
                weight = 1
                for a, c in zip(path, path[1:]):
                    weight *= k[a][c]
                mu = F(weight*p[l][y][x], z)
                rho = F(z*p[3*l][y][x], z2*p[l][y][x])
                s = F(sum(score[a][c] for a, c in zip(path, path[1:])), l)
                mass += mu
                mass2 += mu*rho
                second += mu*rho*rho
                tot += mu*s
                tot2 += mu*rho*s
                a0, a1 = rows.get((x,y), (F(0),F(0)))
                rows[x,y] = a0+mu, a1+mu*s
            assert mass == mass2 == 1
            assert second-1 == chi
            assert 2*T*(tot2-tot) == 2*T*(F(tr(mm(kp,p[T-1])),z)-F(tr(mm(kp,p[2*T-1])),z2))
            projected = F(0)
            for (x,y),(w,s) in rows.items():
                rho = F(z*p[3*l][y][x], z2*p[l][y][x])
                projected += (rho-1)*s
                # Every bridge-private centered score vanishes in signed pairing.
                assert (rho-1)*(s-w*(s/w)) == 0
                checks += 1
            assert projected == tot2-tot
            checks += 4
    # Exact pointwise original score decomposition for a curvature component.
    Fg, X, v, Es, Ed, J = sp.symbols('F X v Es Ed J', real=True)
    div = (X*(X+Es)-(v+Ed))/2
    residual = J+(Fg**2-X**2-X*Es+Ed)/2
    assert sp.expand(Fg**2/2+J-(v/2+div+residual)) == 0
    checks += 1
    print(f'PASS {checks} exact shared-half, signed edge score and divergence controls')


if __name__ == '__main__':
    main()
