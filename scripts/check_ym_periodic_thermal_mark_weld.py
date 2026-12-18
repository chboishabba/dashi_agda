#!/usr/bin/env python3
"""P.29 finite rational controls; no continuous Wilson or continuum proof."""
from fractions import Fraction as F
from itertools import product
from math import prod

checks = 0

def check(x):
    global checks
    assert x
    checks += 1

def matmul(a, b):
    return [[sum((x*y for x,y in zip(row,col)), F(0)) for col in zip(*b)] for row in a]

def tr(a):
    return sum((a[i][i] for i in range(len(a))), F(0))

def transpose(a):
    return list(map(list, zip(*a)))

def diag_pow(vals, n):
    return [[x**n if i == j else F(0) for j in range(len(vals))] for i,x in enumerate(vals)]

def kernel(seed, n):
    return [[F(((i+2)*(j+3)+seed*(i-j+4)) % 13-6, 7) for j in range(n)] for i in range(n)]

for vals in ([F(1),F(3,4),F(1,2)], [F(1),F(7,8),F(1,2),F(1,4)], [F(1),F(1),F(2,3),F(1,3)]):
    n = len(vals)
    for f,r,v,seed in product((1,2),(1,2,3),(2,4,6),range(5)):
        # L=4f+2r+2v, t=v+L/2; choose square eigenvalues to
        # avoid irrational half powers without restricting the algebra.
        lam = [x*x for x in vals]
        L = 4*f+2*r+2*v
        t = v+L//2
        D = kernel(seed,n)
        Y = matmul(matmul(diag_pow(vals,v),D),diag_pow(vals,r))
        M = matmul(Y,transpose(Y))
        H = tr(matmul(M,M))
        B = matmul(matmul(D,diag_pow(lam,r)),transpose(D))
        Bv = matmul(B,diag_pow(lam,v))
        check(H == tr(matmul(Bv,Bv)))
        Z = sum(x**L for x in lam)
        for flags in product((False,True),repeat=n):
            T = sum(x**L for x,flag in zip(lam,flags) if flag)
            raw = sum((D[i][j]**2 * lam[i]**t * lam[j]**r for i in range(n) if flags[i] for j in range(n)), F(0))
            check(raw == sum((lam[i]**(L//2)*M[i][i] for i in range(n) if flags[i]), F(0)))
            check(raw**2 <= T*H)
            check((raw/Z)**2 <= (T/Z)*(H/Z))
        for short in range(1,v+1):
            Href = sum((B[i][j]**2 * lam[i]**short * lam[j]**(2*v-short) for i in range(n) for j in range(n)), F(0))
            check(H <= Href)
        # Normalized thermal tail, with no dimension factor except trace.
        for q in sorted(set(lam)):
            for short in (L//4,L//2,3*L//4):
                tail = sum(x**L for x in lam if x<=q)
                Zshort = sum(x**short for x in lam)
                check(tail <= q**(L-short)*Zshort)

# A cluster may contain multiple near-vacua, but ratios in a fixed band
# require a thermally occupied high long-arc state when the cross-gap holds.
for low,high,qlo,qhi in product((F(9,10),F(19,20),F(99,100)),(F(1,4),F(1,2)),(F(3,5),F(7,10)),(F(4,5),F(17,20))):
    if not (high/low < qlo <= qhi < low):
        continue
    levels = (F(1),low,high,high*F(4,5),high*F(9,10))
    for i,j in product(levels,repeat=2):
        if qlo <= j/i <= qhi:
            check(i <= high)

# Exact product anchor: one-link tail and product trace estimates.
for vals,n,N in product(((F(1),F(1,2),F(1,3)),(F(1),F(3,4),F(2,3),F(1,4))),range(2,10),range(1,9)):
    tail=sum(x**n for x in vals[1:]); bound=max(vals[1:])**(n-2)*sum(x*x for x in vals[1:]);
    check(tail<=bound)
    check((1+tail)**N <= (1+bound)**N)
    # (1+x)^N-1 <= N*x*(1+x)^(N-1)
    check((1+tail)**N-1 <= N*tail*(1+tail)**(N-1))

# Gapped transfer with exponentially many thermally populated high states.
# P has eigenvalues 1, 1/2 and 3/8, with D=2^L copies of both high levels.
# A=P^(f/2) B P^(f/2) with B swapping high bands. Work with |A|^2.
for L in range(8,32,2):
    D=2**L; f=1; r=1; t=L-2*f-r
    Z=1+D*F(1,2)**L+D*F(3,8)**L
    soft=D*(F(1,2)*F(3,8))**f*F(1,2)**t*F(3,8)**r/Z
    check(soft==F(3,4)**(f+r)/Z)
    check(soft>=F(3,16))
    check(D*F(1,2)**L/Z>=F(1,3))
    # High-band four-mark moment at fixed short gaps is bounded; no large mark needed.
    v=L//2-2*f-r
    if v>=1:
        fourth=D*(F(1,2)*F(3,8))**(2*f)*(F(1,2)**(2*v)*F(3,8)**(2*r)+F(3,8)**(2*v)*F(1,2)**(2*r))/Z
        check(fourth<=1)
print(f'{checks} exact assertions PASS')
