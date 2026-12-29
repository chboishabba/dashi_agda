"""Johl Brown / DASHI. Direct conditional interval receiver from EP Theorem 3.
Ernvall-Hytonen--Palojarvi, arXiv:2003.01925v4, pp.2-3, Theorem 3.
GRH at q and every divisor is required. No li normalization or prime test.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt
from grh_ep_interval import MAX_BITS, PI_LO, floor, log_bounds, root_upper, phi_bounds

SOURCE = 'EP:arXiv:2003.01925v4:Theorem3:interval-weighted'


@lru_cache(maxsize=256)
def remainder_upper(q):
    if not (3 <= q and q.bit_length() <= MAX_BITS):
        raise ValueError('EP modulus')
    _, Q = log_bounds(q)
    if q < 400000:
        X = root_upper(q)
        return F('.014')*X*Q+F('.034')*X+F('3.679')*Q+F('263.886')
    if q < 10**29:
        return F('1.858')*Q**2+F('3.679')*Q+F('104.626')
    _, V = log_bounds(Q)
    return (F('.297')*V+F('.603'))*Q**2+F('3.679')*Q+F('104.626')


@lru_cache(maxsize=256)
def weighted_error_upper(q, x):
    if not (3 <= q and 2 <= x and max(q.bit_length(), x.bit_length()) <= MAX_BITS):
        raise ValueError('EP weighted domain')
    pl, _ = phi_bounds(q)
    _, Q = log_bounds(q)
    l, L = log_bounds(x)
    X = root_upper(x)
    return ((F(1,8*pl)+F(1,6))/PI_LO*X*L**2
            +(F('.184')*Q+F('8.250'))*X*L
            +(F('5.314')*Q+F('124.318'))*X
            +(F('5.048')*Q**2+F('109.573')*Q+F('725.316'))*X/l
            +(F('2.015')*Q+F('.5'))*L+remainder_upper(q))


def iroot(n, k):
    """Largest integer r with r**k <= n; exact binary search."""
    if n < 0 or k < 1:
        raise ValueError('root domain')
    if k == 1 or n < 2:
        return n
    if k == 2:
        return isqrt(n)
    lo, hi = 1, 1 << ((n.bit_length()+k-1)//k)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**k <= n:
            lo = mid
        else:
            hi = mid
    return lo


@lru_cache(maxsize=256)
def power_budget(lo, hi):
    """Upper bound for proper prime-power mass divided by log(hi).
    Count all integer bases in the exact k-th-root interval, not just primes
    or selected residues; their weight log(p) is <= log(hi)/k.
    """
    if not (2 <= lo <= hi and hi.bit_length() <= MAX_BITS):
        raise ValueError('power scope')
    return sum((F(iroot(hi,k)-iroot(lo,k), k) for k in range(2,hi.bit_length())), F(0))


@dataclass(frozen=True)
class WeightedIntervalBound:
    source: str
    q: int
    a: int
    lo: int
    hi: int
    weighted_lower: F
    power_budget: F
    lower: F
    count: int


def certify(q, a, lo, hi):
    if not (3 <= q and 2 <= lo < hi and max(q.bit_length(),hi.bit_length()) <= MAX_BITS and gcd(a,q)==1):
        raise ValueError('EP weighted scope')
    _, pu = phi_bounds(q)
    w = F(hi-lo,pu)-weighted_error_upper(q,lo)-weighted_error_upper(q,hi)
    p = power_budget(lo,hi)
    l,L = log_bounds(hi)
    # The sign matters: divide a negative lower numerator by the LOWER log.
    m = w/(L if w>=0 else l)-p
    return WeightedIntervalBound(SOURCE,q,a%q,lo,hi,w,p,m,max(0,floor(m)+1))


def verify(receipt,q,a,lo,hi):
    if not isinstance(receipt,WeightedIntervalBound) or q<3 or receipt.source!=SOURCE:
        return False
    if (receipt.q,receipt.a,receipt.lo,receipt.hi)!=(q,a%q,lo,hi):
        return False
    try:
        return receipt==certify(q,a,lo,hi)
    except (ValueError,ArithmeticError,TypeError,OverflowError):
        return False


def search(q,a,lo,cap,min_count=1,attempts=64):
    if not (3<=q and 2<=lo<cap and max(q.bit_length(),cap.bit_length())<=MAX_BITS and gcd(a,q)==1 and min_count>0 and 1<=attempts<=64):
        raise ValueError('search scope')
    span=min(q,cap-lo)
    for _ in range(attempts):
        r=certify(q,a,lo,lo+span)
        if r.count>=min_count:
            return r
        if r.hi==cap:
            break
        span=min(2*span,cap-lo)
    return None


def self_test():
    from sympy import primerange, totient
    import mpmath as mp
    from grh_ep_interval import search as ep1_search
    mp.mp.dps=80
    def real(r):return mp.mpf(r.numerator)/r.denominator
    roots=0
    for b in (2,3,5,17,257,2**40+7):
        for k in (2,3,4,7,17,64):
            for t in (b**k-1,b**k,b**k+1):
                r=iroot(t,k);assert r**k<=t<(r+1)**k;roots+=1
    # Exact independent enumeration of every integer power in bounded scope.
    intervals=0
    powers=[(b**k,k) for b in range(2,65) for k in range(2,13) if b**k<=4096]
    for lo in (2,3,7,16,48,63,99,256,1000,2048,4095):
        for hi in (lo,min(4096,lo+1),min(4096,lo+99),4096):
            want=sum((F(1,k) for n,k in powers if lo<n<=hi),F(0))
            assert power_budget(lo,hi)==want;intervals+=1
    # The literal weighted bound is compared with independently evaluated
    # published constants, including both sides of the two R1 boundaries.
    endpoints=0
    for q in (3,49,4097,399999,400000,10**29-1,10**29):
        Q=mp.log(q);phi=int(totient(q));X=mp.sqrt(q)
        if q<400000:R=mp.mpf('.014')*X*Q+mp.mpf('.034')*X+mp.mpf('3.679')*Q+mp.mpf('263.886')
        elif q<10**29:R=mp.mpf('1.858')*Q**2+mp.mpf('3.679')*Q+mp.mpf('104.626')
        else:R=(mp.mpf('.297')*mp.log(Q)+mp.mpf('.603'))*Q**2+mp.mpf('3.679')*Q+mp.mpf('104.626')
        for x in (2,3,q,10*q):
            L=mp.log(x);X=mp.sqrt(x)
            E=(1/(8*mp.pi*phi)+1/(6*mp.pi))*X*L**2+(mp.mpf('.184')*Q+mp.mpf('8.250'))*X*L+(mp.mpf('5.314')*Q+mp.mpf('124.318'))*X+(mp.mpf('5.048')*Q**2+mp.mpf('109.573')*Q+mp.mpf('725.316'))*X/L+(mp.mpf('2.015')*Q+mp.mpf('.5'))*L+R
            assert real(weighted_error_upper(q,x))>=E;endpoints+=1
    schedules=0;mutations=0;enumerated=0
    cases=[(3,1,3,10**7),(7,3,100,10**8),(49,2,1000,10**10),(121,7,500,10**12),(4097,1,4097,10**16),(49,2,2,10**10),(3,2,461168601842738790398,461178601842738790401)]
    for q,a,lo,cap in cases:
        r=search(q,a,lo,cap,3);assert r and verify(r,q,a,lo,r.hi) and r.count>=3
        for bad in (replace(r,count=r.count+1),replace(r,source='GRH-proved'),replace(r,power_budget=r.power_budget-1),replace(r,a=r.a+q),replace(r,weighted_lower=r.weighted_lower+1)):
            assert not verify(bad,q,a,lo,r.hi);mutations+=1
        assert not verify(r,q,-a,lo,r.hi);mutations+=1
        if r.hi<=10**7:
            actual=sum(p%q==a%q for p in primerange(lo+1,r.hi+1));assert actual>=r.count;enumerated+=1
        old=ep1_search(q,a,lo,cap,3,64,4) if lo>=q else None
        print(f'EP3 q={q} lo={lo} hi={r.hi} lower={r.count} EP1_hi={old.hi if old else "none"}')
        schedules+=1
    r=certify(3,1,2,3);assert r.weighted_lower<0 and r.count==0
    assert search(3,1,2,3,1) is None
    for args in ((2,1,2,10),(9,3,2,10),(3,1,1,10),(3,1,3,3)):
        try:certify(*args);assert False
        except ValueError:pass
    print(f'PASS roots={roots} power_intervals={intervals} endpoints={endpoints} schedules={schedules} mutations={mutations} enumerated={enumerated} domain_refusals=4')


if __name__=='__main__':
    self_test()
