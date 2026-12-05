#!/usr/bin/env python3
"""Exact finite exchange, signed constraint and Gaussian alias comparators."""
from fractions import Fraction as F
from itertools import product, combinations
import sympy as S


def run():
    count = 0
    # Original positive stationary Markov comparator: P=q I+(1-q) Pi.
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        for q in map(F, (0, F(1, 5), F(1, 2), F(9, 10), 1)):
            P = S.Matrix(n, n, lambda i,j: q*(i==j)+(1-q)/n)
            W = S.Matrix(len(pairs), len(pairs), lambda i,j:
                P[pairs[i][0],pairs[j][0]]*P[pairs[i][1],pairs[j][1]]-
                P[pairs[i][0],pairs[j][1]]*P[pairs[i][1],pairs[j][0]])
            for i,j in pairs:
                v = S.Matrix([int(a==i)-int(a==j)-int(b==i)+int(b==j) for a,b in pairs])
                assert W*v == q*v; count += 1
            assert (W-q*S.eye(W.rows))*(W-q*q*S.eye(W.rows)) == S.zeros(W.rows); count += 1
            P2=P*P
            assert W*W == S.Matrix(len(pairs),len(pairs),lambda i,j:
                P2[pairs[i][0],pairs[j][0]]*P2[pairs[i][1],pairs[j][1]]-
                P2[pairs[i][0],pairs[j][1]]*P2[pairs[i][1],pairs[j][0]]); count += 1
    # Signed active constraints over GF(2): exact conditional characters.
    masks=(3,5,6,9,10,12,15)
    for chosen in combinations(masks,3):
        for rhs in product((0,1),repeat=3):
            sols=[x for x in range(16) if all((x&m).bit_count()%2==r for m,r in zip(chosen,rhs))]
            span={0:0}; consistent=True
            for m,r in zip(chosen,rhs):
                for a,b in list(span.items()):
                    if (a^m) in span and span[a^m]!=(b^r): consistent=False
                    span[a^m]=b^r
            assert bool(sols)==consistent; count += 1
            if not sols: continue
            assert len(sols)*len(span)==16; count += 1
            for t in range(16):
                v=F(sum((-1)**((t&x).bit_count()%2) for x in sols),len(sols))
                assert v==((-1)**span[t] if t in span else 0); count += 1
    # Normalized Gaussian retained aliases: exact scalar rational mixtures.
    for weights in product(range(1,4),repeat=3):
        for rates in product((F(1,4),F(1,2),F(3,4)),repeat=3):
            z=sum(weights); moments=[sum(F(w,z)*r**b for w,r in zip(weights,rates)) for b in range(5)]
            for b in range(5):
                assert min(rates)**b<=moments[b]<=max(rates)**b; count += 1
            assert moments[2]-moments[1]**2==sum(F(weights[i]*weights[j],z*z)*(rates[i]-rates[j])**2 for i,j in combinations(range(3),2)); count += 1
    print('PASS',count,'exact finite assertions; no interacting Wilson gap claim')

if __name__=='__main__': run()
