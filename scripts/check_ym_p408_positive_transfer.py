#!/usr/bin/env python3
"""Exact finite SU(2) transfer controls for the P.408 local polynomial.

The character basis here is the gauge-invariant space of ONE spatial
square with four distinct links and one spatial plaquette. All temporal
links and its spatial weight are integrated, including the periodic
closing arc. It is a small exact control of the full-graph transfer
identity, not a four-dimensional continuum calculation.
Classical SU(2) fusion/Haar, Wilson transfer, and DASHI's original
positive polynomial cylinder are the mathematical owners.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial, comb, lcm
import argparse


def character_coefficients(beta, degree):
    """p_N(beta*(1+chi_1/2)) in chi_j, j twice the spin."""
    if beta < 0 or degree < 0:
        raise ValueError('nonnegative beta and degree required')
    out = [Q(0)] * (degree + 1)
    row = [Q(1)]
    for k in range(degree + 1):
        weight = beta**k / factorial(k)
        for j, value in enumerate(row):
            out[j] += weight * value
        if k < degree:
            nxt = [Q(0)] * (len(row) + 1)
            for j, value in enumerate(row):
                nxt[j] += value
                nxt[j+1] += value / 2
                if j:
                    nxt[j-1] += value / 2
            row = nxt
    return out


def fuse_with_weight(i, j, b):
    return sum((b[k] for k in range(abs(i-j), min(i+j, len(b)-1)+1, 2)), Q(0))


def square_transfer(beta, degree):
    """Return the exact character Gram and weighted marked Gram matrices."""
    b = character_coefficients(beta, degree)
    # Each spatial link has central convolution eigenvalue b_j/(j+1).
    # The four-link cycle quotient retains exactly one character per j.
    a = [(v / (j+1))**4 for j, v in enumerate(b)]
    G = [[fuse_with_weight(i, j, b) for j in range(degree+1)]
         for i in range(degree+1)]
    # F=chi_1/2; integrate the entire V_N F factor, NOT separate means.
    marked = [(b[k-1] if k else Q(0))/2 +
              (b[k+1] if k+1 < len(b) else Q(0))/2
              for k in range(len(b)+1)]
    GF = [[fuse_with_weight(i, j, marked) for j in range(degree+1)]
          for i in range(degree+1)]
    M = [[a[i]*v for v in row] for i, row in enumerate(G)]
    MF = [[a[i]*v for v in row] for i, row in enumerate(GF)]
    return a, G, GF, M, MF


def matmul(A, B):
    BT = list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col)) for col in BT] for row in A]


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def trace_product(A, B):
    return sum(A[i][j]*B[j][i] for i in range(len(A)) for j in range(len(A)))


def integer_matrices(M, MF):
    denom = lcm(*(v.denominator for A in (M, MF) for row in A for v in row))
    return [[[int(v*denom) for v in row] for row in A] for A in (M, MF)]


def periodic_square(beta, degree, period):
    _, _, _, M, MF = square_transfer(beta, degree)
    T, F = integer_matrices(M, MF)
    n = len(T)
    I = [[int(i==j) for j in range(n)] for i in range(n)]
    powers = [I]
    for _ in range(period):
        powers.append(matmul(powers[-1], T))
    Z = trace(powers[period])
    assert Z > 0
    blocks = [matmul(F, powers[t-1]) for t in range(1, period)]
    return [Q(trace_product(blocks[t-1], blocks[period-t-1]), Z)
            for t in range(1, period)]


def direct_cycle_sum(a, G, GF, period, t):
    """Independent exact periodic label enumeration, small degree only."""
    Z = Q(0); numerator = Q(0)
    for labels in product(range(len(a)), repeat=period):
        z = Q(1); n = Q(1)
        for k in range(period):
            i, j = labels[k], labels[(k+1) % period]
            z *= a[i]*G[i][j]
            n *= a[i]*(GF if k in (0,t) else G)[i][j]
        Z += z; numerator += n
    return numerator/Z


def run_checks():
    import sympy as s
    x = s.Symbol('x')
    count = 0
    # Independent polynomial and radial Haar check of the character expansion.
    # For unit S^3, E[x^(2k)] = Catalan(k)/4^k and odd moments vanish.
    def haar(poly):
        return sum(c*s.Rational(comb(2*(m[0]//2),m[0]//2),
                   (m[0]//2+1)*4**(m[0]//2))
                   for m,c in s.Poly(poly,x).terms() if m[0]%2==0)
    for beta in (Q(0),Q(1,3),Q(1),Q(3),Q(6)):
        last = [Q(0)]
        for N in range(13):
            b = character_coefficients(beta,N)
            p = sum(s.Rational(beta**k/factorial(k))*(1+x)**k for k in range(N+1))
            chars = [s.chebyshevu(j,x) for j in range(N+1)]
            assert s.expand(p-sum(s.Rational(v)*c for v,c in zip(b,chars))) == 0
            count += 1
            for j,v in enumerate(b):
                assert v >= 0 and v == haar(p*chars[j])
                assert v >= (last[j] if j < len(last) else 0)
                count += 2
            last = b
    for beta in (Q(1,3),Q(1),Q(6)):
        for N in (0,1,2):
            a,G,GF,_,_ = square_transfer(beta,N)
            c = periodic_square(beta,N,6)
            for t in range(1,6):
                assert c[t-1] == direct_cycle_sum(a,G,GF,6,t)
                assert c[t-1] == c[6-t-1]
                count += 2
            assert c[0] >= c[1] >= c[2]
            count += 1
    # Denominator-cleared normalised eigenvalue comparison, exact rational
    # arithmetic. These test the scalar transport, not the operator theorem.
    for den in range(2,9):
        for k in range(den):
            eps = Q(k,den)
            for l in range(den-k,den+1):
                L=Q(1); LN=Q(l,den)
                for j in range(l+1):
                    lamN=Q(j,den)
                    for m in range(j,min(den,j+k)+1):
                        lam=Q(m,den)
                        assert (1-eps)*lamN*L <= lam*LN
                        assert lam*LN <= lamN*L+eps*L*LN
                        assert abs(lam/L-lamN/LN)<=eps
                        count += 3
    return count


def draw(path, beta, N, period, corr):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
    fig = plt.figure(figsize=(12,7),layout='constrained')
    gs=fig.add_gridspec(2,1,height_ratios=[1,1.3])
    ax=fig.add_subplot(gs[0]); ax.set_axis_off(); ax.set_xlim(0,12);ax.set_ylim(0,3)
    ax.set_title('Complete interacting transfer: integrate a spatial slice, not independent columns',fontsize=14,loc='left',weight='bold')
    labels=[('Original spatial action', 'All plaquettes on the slice'),('Temporal kernel', 'Positive polynomial features'),('Gauge projection', 'Integrate the whole vertex group'),('One slice Gram', 'Keep spatial weight and marks')]
    for j,(a,b) in enumerate(labels):
        left=.2+3*j
        ax.add_patch(FancyBboxPatch((left,1.12),2.6,1.05,boxstyle='round,pad=0.10',facecolor='#e8eff5',edgecolor='#345a73'))
        ax.text(left+1.3,1.78,a,ha='center',fontsize=11,weight='bold');ax.text(left+1.3,1.38,b,ha='center',fontsize=9)
        if j<3:ax.add_patch(FancyArrowPatch((left+2.68,1.64),(left+2.97,1.64),arrowstyle='->',mutation_scale=13,color='#345a73'))
    ax.text(6,.52,'Repeat the same full Gram around the periodic time circle; subtract the two marked traces before dividing by the shared partition.',ha='center',fontsize=10,wrap=True)
    ax=fig.add_subplot(gs[1]); ts=list(range(1,period))
    ax.plot(ts,[float(c) for c in corr],marker='o',label='Exact rational polynomial correlation')
    ax.axvline(period/2,color='#9a6730',ls='--',label='Periodic midpoint')
    ax.set_xlabel('Temporal separation (lattice steps)');ax.set_ylabel('Plaquette correlation');ax.grid(alpha=.25);ax.legend(loc='best')
    ax.set_title(f'Executed control: one interacting spatial square, β={beta}, degree {N}, period {period}',loc='left',fontsize=12)
    ax.text(.02,.04,'Finite square only — not 4D Yang–Mills data or a continuum mass-gap certificate.',transform=ax.transAxes,fontsize=10,bbox={'facecolor':'white','alpha':.85,'edgecolor':'none'})
    fig.savefig(path,dpi=160)


def main():
    p=argparse.ArgumentParser();p.add_argument('--plot');p.add_argument('--beta',type=Q,default=Q(6));p.add_argument('--degree',type=int,default=48);p.add_argument('--period',type=int,default=6);args=p.parse_args()
    if args.period<6 or args.period%2 or args.degree<0: raise ValueError('even period >=6 and nonnegative degree required')
    count=run_checks();print(f'{count} exact assertions passed',flush=True)
    c=periodic_square(args.beta,args.degree,args.period)
    # 4 temporal + 1 spatial plaquettes per time on this particular graph.
    tail=min(Q(1),(2*args.beta)**(args.degree+1)/factorial(args.degree+1))
    radius=4*min(Q(1),5*args.period*tail)
    decrement=c[0]-c[1]
    assert decrement>=0 and c==list(reversed(c))
    print(f'square polynomial decrement={float(decrement):.12g}; original-square absolute radius={float(radius):.12g}',flush=True)
    print(f'original-square interval=[{float(decrement-radius):.12g},{float(decrement+radius):.12g}]',flush=True)
    if args.plot:draw(args.plot,args.beta,args.degree,args.period,c)

if __name__=='__main__':
    main()
