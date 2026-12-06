#!/usr/bin/env python3
"""Exact finite comparators for slab response and exceptional marked weights."""
from fractions import Fraction as F
from itertools import product


def run():
    count = 0
    # Reversible positive Markov comparator with a nonuniform invariant law.
    for n in range(3, 7):
        pi = [F(i+1, n*(n+1)//2) for i in range(n)]
        for cut in range(1, n):
            a = sum(pi[:cut]); f = [F(i<cut)-a for i in range(n)]
            v = sum(pi[i]*f[i]**2 for i in range(n))
            for q in (F(1,4), F(1,2), F(3,4)):
                r = q/2
                P = [[r*(i==j)+(1-r)*pi[j]+(q-r)*f[i]*f[j]*pi[j]/v
                      for j in range(n)] for i in range(n)]
                J = [[pi[i]*P[i][j] for j in range(n)] for i in range(n)]
                assert all(sum(row)==1 and min(row)>=0 for row in P); count += 1
                assert all(sum(P[i][j]*f[j] for j in range(n))==q*f[i] for i in range(n)); count += 1
                for h in range(1, 5):
                    k = [[F((i+j+1)**h, h+1) for j in range(n)] for i in range(n)]
                    row = [sum(P[i][j]*k[i][j] for j in range(n)) for i in range(n)]
                    m = sum(pi[i]*row[i] for i in range(n)); d = 1-q
                    g = [x-m for x in row]
                    z = sum(pi[i]*g[i]*f[i] for i in range(n))/v
                    u = [z*f[i]/d+(g[i]-z*f[i])/(1-r) for i in range(n)]
                    assert sum(pi[i]*u[i] for i in range(n))==0; count += 1
                    assert all(u[i]-sum(P[i][j]*u[j] for j in range(n))==g[i] for i in range(n)); count += 1
                    eta = [[J[i][j]*(f[i]-f[j])**2/(2*d*v) for j in range(n)] for i in range(n)]
                    assert sum(map(sum,eta))==1; count += 1
                    energy = sum(eta[i][j]*(k[i][j]+u[i]+u[j]-m) for i,j in product(range(n),repeat=2))-2*sum(pi[i]*u[i]*f[i]**2/v for i in range(n))
                    signed = -sum(J[i][j]*f[i]*f[j]*(k[i][j]-m) for i,j in product(range(n),repeat=2))/(d*v)
                    assert energy==signed; count += 1
                    assert energy==sum(eta[i][j]*(k[i][j]-m) for i,j in product(range(n),repeat=2))-sum(pi[i]*g[i]*f[i]**2 for i in range(n))/(d*v); count += 1
                # A polynomial filter is the exact finite functional calculus.
                for coeff in ((1,), (1,-2,1), (0,1,-1), (2,0,-1,1)):
                    x = f[:]; out = [F(0)]*n
                    for c in coeff:
                        out = [y+c*z for y,z in zip(out,x)]
                        x = [sum(P[i][j]*x[j] for j in range(n)) for i in range(n)]
                    assert out==[sum(c*q**j for j,c in enumerate(coeff))*z for z in f]; count += 1
                    C = sum(abs(c) for c in coeff)
                    assert sum(pi[i]*out[i]**4 for i in range(n))<=C**4*sum(pi[i]*f[i]**4 for i in range(n)); count += 1
                    for mask in range(1<<n):
                        inds=[i for i in range(n) if (mask>>i)&1]
                        prob=sum(pi[i] for i in inds)
                        # Squared p=4 Holder bound, no floating square roots.
                        assert sum(pi[i]*out[i]**2 for i in inds)**2<=prob*sum(pi[i]*out[i]**4 for i in range(n)); count += 1
    # Actual dyadic root spacing count comparator for inflated periodic boxes.
    # Dimension-four product count follows from the one-dimensional count.
    for J in range(5):
        N=2**(J+4)
        for j,k in product(range(J+1),repeat=2):
            R=2*(2**j+2**k)
            for x in range(0,N,2**j):
                nr=sum(min((x-y)%N,(y-x)%N)<=R for y in range(0,N,2**k))
                assert nr<=1+(2*R)//2**k; count += 1
                assert nr**4<=9**4*max(1,2**(4*(j-k))); count += 1
    # Weighted rooted animal tail and joint sparse posterior cost arithmetic.
    for degree in (2,3,5,10):
        for p in (F(1,1000),F(1,10000)):
            rho=degree**2*p
            for m in range(1,8):
                assert sum(rho**k for k in range(m,m+12))<=rho**m/(1-rho); count += 1
    print('PASS',count,'exact rational/integer assertions; finite comparators only')

if __name__=='__main__': run()
