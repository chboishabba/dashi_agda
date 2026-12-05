#!/usr/bin/env python3
"""Exact scalar and original Q8 cycle donor checks; NOT continuum YM."""
from fractions import Fraction as F
from itertools import combinations, product
import sympy as S
from check_ym_terminal_slab_curvature import G, word, inv, conv, w


def psd(A):
    assert A == A.T
    count = 0
    for k in range(1, A.rows + 1):
        for ids in combinations(range(A.rows), k):
            assert A.extract(ids, ids).det() >= 0
            count += 1
    return count


def run():
    count = 0
    for den in range(1, 17):
        for num in range(den + 1):
            x = F(num, den)
            t = x
            for b in range(1, 33):
                assert t == 1 - (1-x)**b
                assert (1+(b-1)*x)*t >= b*x
                t = x+(1-x)*t
                count += 2
    # Same original temporal-only Q8 four-edge cycle convolution donor.
    a = {x: w(x) for x in G}
    a4 = conv(conv(a, a), conv(a, a))
    K = S.Matrix([[sum(a4[word(x,g,inv(y),inv(g))] for g in G)
                   for y in G] for x in G])
    n = len(G)
    I = S.eye(n)
    one = S.ones(n, 1)
    row = sum(K.row(0))
    assert K*one == row*one and min(K) > 0
    T = K/row
    count += psd(T) + psd(I-T)
    # Gauge-invariant identity-holonomy readout; noncommuting conditional cut.
    classes = [[i for i,x in enumerate(G) if x == 1],
               [i for i,x in enumerate(G) if x != 1]]
    P = S.zeros(n)
    for cl in classes:
        for i,j in product(cl, repeat=2):
            P[i,j] = S.Rational(1,len(cl))
        for i,j in product(cl, repeat=2):
            for y,z in product(range(n), repeat=2):
                assert K[i,y]*K[j,z] <= 256*K[i,z]*K[j,y]
                count += 1
    assert P*P == P and P == P.T and P*T != T*P
    Q = I-P
    q = S.Rational(15,17)
    c = (1-q*q)/2
    count += psd(I-T-c*Q)
    for b in (1,2,4,8,16):
        cb = b*c/(1+(b-1)*c)
        count += psd(I-T**b-cb*Q)
    print('PASS', count, 'counted exact assertions; local comparator only; c=', c, flush=True)

if __name__ == '__main__':
    run()
