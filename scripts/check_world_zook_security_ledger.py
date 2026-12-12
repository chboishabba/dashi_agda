"""Defensive arithmetic ledger; hypothetical rates, not a deployed configuration.
No PoW discount, no cryptographic security or transcript claims.
"""
from fractions import Fraction as Q
from itertools import product
from math import log2


def min_queries(agreement, cap):
    assert 0 < agreement < 1 and 0 < cap < 1
    n, e = 0, Q(1)
    while e > cap:
        e *= agreement
        n += 1
    assert agreement**n <= cap < agreement**(n-1)
    return n


def main():
    target = 128
    agreement = Q(21,40)  # rho=1/4, eta=sqrt(rho)/20
    print('hypothetical equal-allocation query budget:')
    for slots in (1,2,4,8,16,32,64,128):
        reserve = (slots-1).bit_length()
        cap = Q(1,2**(target+reserve))
        n = min_queries(agreement, cap)
        assert slots*agreement**n <= Q(1,2**target)
        print(slots,target+reserve,n)
    cap = Q(1,2**target)
    assert 32*cap > cap
    print('32 local 128-bit terms: aggregate upper-bound bits',-log2(32*cap))
    # Scaled terminal and deferred constraint recurrence, exhaustive F7.
    p=7; cases=0
    for a,b,c,d,x in product(range(p),repeat=5):
        assert (b*(a*x+c)+d)%p == ((b*a)*x+b*c+d)%p
        cases+=1
    reconcile=0
    for g,d,v in product(range(p),repeat=3):
        if g:
            assert (((d+g*v)-d)*pow(g,-1,p))%p==v
            reconcile+=1
    print('scale recurrence',cases,'nonzero mask reconciliation',reconcile)
    print('PASS; conditional arithmetic only')

if __name__=='__main__':main()
