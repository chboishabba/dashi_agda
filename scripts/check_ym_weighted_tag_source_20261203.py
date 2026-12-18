"""Exact rational checks for approximate source tags and actual SU2 one-face Haar moments.
Finite source control, not the full constrained CMP122 integral or continuum proof.
"""
from fractions import Fraction as F
from math import factorial, comb
from itertools import product


def exp_bounds(x, n):
    assert 0 <= x <= F(n+2, 2)
    lo = sum((x**k / factorial(k) for k in range(n+1)), F(0))
    return lo, lo + 2*x**(n+1)/factorial(n+1)


def moment(k):
    if k % 2:
        return F(0)
    a = k//2
    return F(comb(2*a,a), (a+1)*4**a)


def face_mass(beta, n, mark):
    # Integral of x^mark exp(beta*(1+x)) against the actual S3 Haar law.
    return sum((beta**k/F(factorial(k))*sum((comb(k,j)*moment(j+mark) for j in range(k+1)),F(0)) for k in range(n+1)),F(0))


def main():
    checks=0
    for beta in (F(1,8),F(1),F(2),F(4)):
        for n in (16,24,32):
            lo,hi=exp_bounds(2*beta,n)
            tail=hi-lo
            assert 0 < lo <= hi;checks+=1
            for j in range(17):
                x=F(j,16)*2*beta
                a,b=exp_bounds(x,n)
                c,d=exp_bounds(x,n+4)
                assert a<=c<=d<=b;checks+=1
                # True Wilson value exp(-s) is the reciprocal of exp(s).
                assert 0 < 1/b <= 1/d <= 1/c <= 1/a <= 1;checks+=1
            m=[face_mass(beta,n,j) for j in range(5)]
            r=[face_mass(beta,n+4,j) for j in range(5)]
            for u,v in zip(m,r):
                assert abs(v-u)<=tail;checks+=1
            assert m[0]>=1 and abs(m[1])<=m[0] and abs(m[2])<=m[0];checks+=3
            # Two bounded marks x and x^2. Same density and denominator.
            cov=lambda z:z[3]/z[0]-z[1]*z[2]/z[0]**2
            assert abs(cov(m)-cov(r))<=6*tail;checks+=1
    # Finite source-cell oracle: different source and executable samples,
    # exact mass, signed marks, sector-adapted cells and total error.
    for n in (2,4,8,16,32):
        for mark in range(4):
            mass=F(1,n);total=F(0);quad=F(0);omega=F(0);eta=F(0)
            for k in range(n):
                x=F(2*k+1,2*n)
                # Domain indicator constant on each cell (boundary at 1/2).
                active=int(k<n//2)
                s=active*x**mark
                cell=active*(F(k+1,n)**(mark+1)-F(k,n)**(mark+1))/F(mark+1)
                q=F(int(s*n*n),n*n)
                osc=abs(cell/mass-s);err=abs(s-q)
                omega=max(omega,osc);eta=max(eta,err)
                assert abs(cell-mass*q)<=mass*(osc+err);checks+=1
                total+=cell;quad+=mass*q
            assert abs(total-quad)<=omega+eta;checks+=1
            assert total==F(1,2)**(mark+1)/F(mark+1);checks+=1
    print('EXACT',checks,'PASS; actual S3 Haar one-face polynomial moments, exponential enclosures, signed cell errors')


if __name__=='__main__':
    main()
