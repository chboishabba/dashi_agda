"""Exact scalar majorant and integer cutoff certificate regressions.
No claim of analytic or Lean kernel acceptance.
"""
from fractions import Fraction as F
from itertools import product


def main():
    assert F(10,1) / F(11,95) < 100
    assert 27+100+720 <= 850
    assert 33*35+5*35+F(5,2)+60 <= 1500
    assert 100*850+1500+2 <= 87000
    assert 87000+2 <= 100000
    scalar = 0
    for L,s,A,c in product(range(1,33),range(1,17),(1,50,100),(F(1,2),F(3,4),F(1))):
        J=2*L
        U=5*L
        P=s
        zero=27*s*L+10*s*J*U+60*s*s*(2*U+2*c)/P
        gamma=s*(33*35*L+5*35*L*L+F(5,2)*L*L+30*(L+1))
        assert zero <= 850*s*L*L
        assert gamma <= 1500*s*L*L
        assert A*zero+gamma+2*s*L <= 87000*s*L*L
        scalar += 1
    cutoffs=0
    for r in range(4097):
        m=r+1
        ell=m.bit_length()
        k=r+40+2*ell
        assert 2**ell > m
        assert k<=3*r+42
        assert 1+r+2*k<=85*m
        assert 100000*(1+r+2*k)**2+2*k<=722500084*m*m
        assert (1<<r)*(100000*(1+r+2*k)**2+2*k)<1<<k
        cutoffs+=1
    print(f'PASS scalar={scalar} integer_cutoffs={cutoffs} constants=5')


if __name__=='__main__':
    main()
