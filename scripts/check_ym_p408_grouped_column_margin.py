"""Grouped temporal kernel and full-column comparison controls (BA21--23).
Exact finite positive-kernel checks; no isotropic or continuum gap claim.
"""
from fractions import Fraction as F
from itertools import product
from math import tanh, atanh


def mul(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def ratio_checks():
    count=0
    for r in (F(1,5),F(1,2),F(3,4)):
        K=[[(1+r)/2,(1-r)/2],[(1-r)/2,(1+r)/2]]
        for m in range(2,20):
            eps=r**m
            if eps>F(1,256): continue
            A=1+F(1,12*m)
            for seed in range(12):
                B=K
                for j in range(1,m):
                    f=[A if (seed+j+i)%3 else 1/A for i in range(2)]
                    B=mul(mul(B,[[f[0],F(0)],[F(0),f[1]]]),K)
                lo=(1-eps)/2/A**(m-1);hi=(1+eps)/2*A**(m-1)
                for i,j in product(range(2),repeat=2):
                    assert lo<=B[i][j]<=hi;count+=1
                # Cross ratio <= R^2; row TV <= (R-1)/(R+1).
                R=hi/lo;bound=(R-1)/(R+1)
                assert B[0][0]*B[1][1] <= R**2*B[0][1]*B[1][0];count+=1
                for h in (F(1,9),F(1,2),F(1),F(2),F(9)):
                    p=B[0][0]*h/(B[0][0]*h+B[0][1]);q=B[1][0]*h/(B[1][0]*h+B[1][1])
                    assert abs(p-q)<=bound;count+=1
    return count


def influence_checks():
    count=0
    theta=F(4,3);tau=F(1,8)
    for m in range(2,129):
        for blocks in (1,2,3,8):
            # Replace each within-block exponential by theta, uniformly for any remainder.
            # Exact rational upper sum of all directed time distances in this finite prefix.
            weighted=sum(theta*m*(theta*tau)**j for j in range(blocks))
            assert weighted<=theta*m/(1-theta*tau);count+=1
            assert 1+2*weighted<=1+F(16,5)*m;count+=1
        for k in range(49):
            s=F(k,48*48*m)
            q=12*s*(1+F(16,5)*m)
            assert q<=F(37,40);count+=1
            assert tanh(atanh(1/256)+4*float(s)*(m-1))<1/8;count+=1
    return count


if __name__=='__main__':
    print('PASS exact rational grouped kernel / row bounds:',ratio_checks())
    print('PASS exact rational budgets and numerical tanh checks:',influence_checks())
    print('BA18–20 to grouped-column strip ratio:',F(256*64,48))
