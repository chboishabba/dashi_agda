"""Johl Brown / DASHI: exact rational EP Theorem 1 interval scheduler.
Source: Ernvall-Hytonen--Palojarvi, arXiv:2003.01925v4, p.2.
Only conditional count bounds; no primality or coverage admission.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt

SOURCE = 'EP:arXiv:2003.01925v4:Theorem1'
SCALE = 1 << 64
TERMS = 32
MAX_BITS = 4096
EXACT_PHI_MAX = 4096


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def outward(lo, hi):
    return F(floor(lo*SCALE), SCALE), F(ceil(hi*SCALE), SCALE)


def series(y):
    assert 0 <= y <= F(1, 3)
    term = y
    total = F(0)
    for j in range(TERMS):
        total += 2*term/(2*j+1)
        term *= y*y
    return total, total + 2*term/((2*TERMS+1)*(1-y*y))


LOG2 = series(F(1, 3))


@lru_cache(maxsize=256)
def log_bounds(x):
    x = F(x)
    if x < 1:
        raise ValueError('log domain')
    k = x.numerator.bit_length()-x.denominator.bit_length()
    if x < (1 << k):
        k -= 1
    y = x/(1 << k)
    lo, hi = series((y-1)/(y+1))
    return outward(k*LOG2[0]+lo, k*LOG2[1]+hi)


def root_upper(x, fourth=False):
    power = 4 if fourth else 2
    target = x*SCALE**power
    n = isqrt(target)
    if fourth:
        n = isqrt(n)
    return F(n+(n**power < target), SCALE)


def atan_bounds(inv, terms):
    t = F(1, inv)
    v = sum((-1)**j*t**(2*j+1)/(2*j+1) for j in range(terms))
    nxt = (-1)**terms*t**(2*terms+1)/(2*terms+1)
    return min(v, v+nxt), max(v, v+nxt)


# Machin: pi = 16 atan(1/5) - 4 atan(1/239).
PI_LO = F(3141592653589793, 10**15)
assert 16*atan_bounds(5, 16)[0]-4*atan_bounds(239, 16)[1] > PI_LO


def phi_bounds(q):
    if q <= EXACT_PHI_MAX:
        p = sum(gcd(a,q)==1 for a in range(q))
        return p,p
    return 2,q  # q>=3: distinct units +/-1, and phi(q)<=q.


@lru_cache(maxsize=256)
def error_upper(q,x):
    if not (3 <= q <= x and x.bit_length() <= MAX_BITS):
        raise ValueError('EP domain')
    pl,_ = phi_bounds(q)
    _,Q = log_bounds(q)
    l,L = log_bounds(x)
    if l <= 1:
        raise ArithmeticError('log-log domain not enclosed')
    _,V = log_bounds(L)
    X,Y = root_upper(x),root_upper(x,True)
    # Every positive factor is bounded above, every denominator below.
    # Retain the original signed constant exactly.
    return ((F(1,8*pl)+F(1,6))/PI_LO*X*L
            +(F('0.184')*Q+F('8.396'))*X
            +(F('6.05')*Q+F('158.745'))*X/l
            +(F('5.048')*Q*Q+F('152.085')*Q+F('1731.270'))*X/l**2
            +(F('0.184')*Q+F('8.250'))*Y*V
            +(F('5.254')*Q*Q+F('121.765')*Q+F('939.260'))*Y
            +(F('80.768')*Q*Q+F('1753.168')*Q+F('11605.056'))*X/l**3
            -F('237.934'))


@dataclass(frozen=True)
class IntervalBound:
    source: str
    q: int
    a: int
    lo: int
    hi: int
    pieces: int
    lower: F
    count: int


@dataclass(frozen=True)
class PartitionBound(IntervalBound):
    """Explicit monotone partition; legacy equal-grid receipts remain unchanged."""
    points: tuple[int, ...]


def partition_points(receipt):
    if type(receipt) is PartitionBound:
        return receipt.points
    return tuple(receipt.lo+(receipt.hi-receipt.lo)*j//receipt.pieces
                 for j in range(receipt.pieces+1))


def certify_partition(q,a,points):
    """Same EP enclosure, retaining the actual partition instead of a grid size."""
    if (type(q) is not int or type(a) is not int or type(points) is not tuple
            or not 2 <= len(points) <= 33 or any(type(x) is not int for x in points)):
        raise ValueError('partition shape')
    lo,hi = points[0],points[-1]
    if not (3 <= q <= lo < hi and hi.bit_length() <= MAX_BITS and gcd(a,q)==1
            and all(u <= v for u,v in zip(points,points[1:]))):
        raise ValueError('partition scope')
    _,pu = phi_bounds(q)
    main = sum((F(v-u,pu)/log_bounds(v)[1]
                for u,v in zip(points,points[1:])), F(0))
    m = main-error_upper(q,lo)-error_upper(q,hi)
    return PartitionBound(SOURCE,q,a%q,lo,hi,len(points)-1,m,
                          max(0,floor(m)+1),points)


@dataclass(frozen=True)
class _AdmittedSection:
    """Internal, in-process reference summary, NOT a serialized proof token."""
    q: int
    a: int
    points: tuple[int, ...]
    main: F
    left_cap: F
    right_cap: F


def _admit_section(receipt,q,a,lo,hi):
    """One independent numerical replay at the boundary of the local fold."""
    if not verify(receipt,q,a,lo,hi):
        raise ValueError('invalid child section')
    left_cap,right_cap = error_upper(q,lo),error_upper(q,hi)
    return _AdmittedSection(q,receipt.a,partition_points(receipt),
                            receipt.lower+left_cap+right_cap,left_cap,right_cap)


def _compose_sections(left,right):
    """Only for admitted in-process values; no log/endpoint reevaluation."""
    if type(left) is not _AdmittedSection or type(right) is not _AdmittedSection:
        raise ValueError('unadmitted section')
    if (left.q,left.a,left.points[-1])!=(right.q,right.a,right.points[0]):
        raise ValueError('incompatible seam')
    if left.right_cap != right.left_cap:
        raise ValueError('nonzero oriented seam residual')
    if len(left.points)+len(right.points)-2 > 32:
        raise ValueError('partition budget')
    return _AdmittedSection(left.q,left.a,left.points+right.points[1:],
                            left.main+right.main,left.left_cap,right.right_cap)


def _project_section(section):
    """Recompute observed zero/count, never copy the children's observations."""
    if type(section) is not _AdmittedSection:
        raise ValueError('unadmitted section')
    p = section.points
    m = section.main-section.left_cap-section.right_cap
    return PartitionBound(SOURCE,section.q,section.a,p[0],p[-1],len(p)-1,m,
                          max(0,floor(m)+1),p)


def glue(left,right):
    """Public replay boundary. Only local admitted summaries compose cheaply."""
    if not isinstance(left,IntervalBound) or not isinstance(right,IntervalBound):
        raise ValueError('invalid child section')
    A = _admit_section(left,left.q,left.a,left.lo,left.hi)
    B = _admit_section(right,right.q,right.a,right.lo,right.hi)
    return _project_section(_compose_sections(A,B))


def restrict(receipt,lo,hi):
    """Re-enclose a subinterval, not a projection of the parent's integer count."""
    if not isinstance(receipt,IntervalBound) or not verify(receipt,receipt.q,receipt.a,receipt.lo,receipt.hi):
        raise ValueError('invalid parent section')
    if not (type(lo) is int and type(hi) is int and receipt.lo <= lo < hi <= receipt.hi):
        raise ValueError('restriction scope')
    return certify_partition(receipt.q,receipt.a,
                             (lo,)+tuple(x for x in partition_points(receipt) if lo<x<hi)+(hi,))


def refine(receipt,points):
    """Insert cuts into the retained partition; no new numerical authority."""
    if not isinstance(receipt,IntervalBound) or not verify(receipt,receipt.q,receipt.a,receipt.lo,receipt.hi):
        raise ValueError('invalid parent section')
    if type(points) is not tuple or any(type(x) is not int or not receipt.lo<x<receipt.hi for x in points):
        raise ValueError('refinement scope')
    return certify_partition(receipt.q,receipt.a,
                             tuple(sorted(partition_points(receipt)+points)))


def certify(q,a,lo,hi,pieces=8):
    if not (3 <= q <= lo < hi and hi.bit_length() <= MAX_BITS and gcd(a,q)==1 and 1 <= pieces <= 32):
        raise ValueError('EP scope')
    # Legacy equal grids and retained sections have one arithmetic owner.
    section = certify_partition(q,a,tuple(lo+(hi-lo)*j//pieces for j in range(pieces+1)))
    return IntervalBound(section.source,section.q,section.a,section.lo,section.hi,
                         section.pieces,section.lower,section.count)


def verify(receipt,q,a,lo,hi):
    """Replay numerical evidence; not proof of GRH or the EP theorem."""
    if (type(receipt) not in (IntervalBound,PartitionBound) or receipt.source!=SOURCE
            or any(type(x) is not int for x in (q,a,lo,hi,receipt.q,receipt.a,
                                                  receipt.lo,receipt.hi,receipt.pieces,receipt.count))
            or type(receipt.lower) is not F or q<=0):
        return False
    if (receipt.q,receipt.a,receipt.lo,receipt.hi)!=(q,a%q,lo,hi):
        return False
    try:
        if type(receipt) is PartitionBound:
            return receipt==certify_partition(receipt.q,receipt.a,receipt.points)
        return type(receipt) is IntervalBound and receipt==certify(receipt.q,receipt.a,receipt.lo,receipt.hi,receipt.pieces)
    except (ValueError,ArithmeticError,TypeError,OverflowError):
        return False


def search(q,a,lo,cap,min_count=1,attempts=32,pieces=8):
    """Geometric candidate endpoints, no monotonicity/minimality assumption."""
    if not (3<=q<=lo<cap and cap.bit_length()<=MAX_BITS and gcd(a,q)==1 and min_count>0 and 1<=attempts<=64 and 1<=pieces<=32):
        raise ValueError('search scope')
    span=min(q,cap-lo)
    for _ in range(attempts):
        hi=lo+span
        r=certify(q,a,lo,hi,pieces)
        if r.count>=min_count:
            return r
        if hi==cap:
            break
        span=min(2*span,cap-lo)
    return None


def self_test():
    from dataclasses import replace
    import mpmath as mp
    mp.mp.dps=100
    # Independent numerical comparisons are checks, not proof premises.
    nlogs=0
    for x in [1,2,3,7,49,4096,10**12,2**4095+123]:
        l,h=log_bounds(x)
        assert mp.mpf(l.numerator)/l.denominator<=mp.log(x)<=mp.mpf(h.numerator)/h.denominator
        nlogs+=1
        for fourth in (False,True):
            u=root_upper(x,fourth)
            assert u**(4 if fourth else 2)>=x
    nerr=0
    for q in (3,7,49,121,4096,4097):
        p=sum(gcd(a,q)==1 for a in range(q))
        for x in (q,10*q,10**8*q):
            L,Q=mp.log(x),mp.log(q);X=mp.sqrt(x);Y=mp.sqrt(X)
            exact=(1/(8*mp.pi*p)+1/(6*mp.pi))*X*L+(mp.mpf('.184')*Q+mp.mpf('8.396'))*X+(mp.mpf('6.05')*Q+mp.mpf('158.745'))*X/L+(mp.mpf('5.048')*Q**2+mp.mpf('152.085')*Q+mp.mpf('1731.270'))*X/L**2+(mp.mpf('.184')*Q+mp.mpf('8.250'))*Y*mp.log(L)+(mp.mpf('5.254')*Q**2+mp.mpf('121.765')*Q+mp.mpf('939.260'))*Y+(mp.mpf('80.768')*Q**2+mp.mpf('1753.168')*Q+mp.mpf('11605.056'))*X/L**3-mp.mpf('237.934')
            u=error_upper(q,x);assert mp.mpf(u.numerator)/u.denominator>=exact;nerr+=1
    from sympy import primerange, isprime
    cases=0
    for q,a,lo,cap in [(3,1,3,10**7),(7,3,100,10**8),(49,2,1000,10**10),(121,7,500,10**12),(4097,1,4097,10**16)]:
        r=search(q,a,lo,cap,3,64,4);assert r and r.count>=3 and verify(r,q,a,lo,r.hi)
        assert not verify(replace(r,count=r.count+1),q,a,lo,r.hi) and not verify(replace(r,source='GRH-proved'),q,a,lo,r.hi)
        assert not verify(replace(r,lo=lo+1),q,a,lo,r.hi) and not verify(replace(r,a=r.a+q),q,a,lo,r.hi)
        other=(-a)%q
        assert not verify(certify(q,other,lo,r.hi,4),q,a,lo,r.hi)
        if r.hi<=10**7:
            actual=sum(p%q==a%q for p in primerange(lo+1,r.hi+1));assert actual>=r.count
        # A positive existence receipt is separately checked, not inferred from EP.
        first=lo+1+(a-lo-1)%q
        found=next((n for n in range(first,min(r.hi+1,first+10000*q),q) if isprime(n)),None)
        assert found is not None and lo<found<=r.hi and found%q==a%q and isprime(found)
        print(f'EP q={q} a={a} lo={lo} hi={r.hi} lower_count={r.count} independently_tested_prime={found}')
        cases+=1
    assert search(3,1,3,4,1) is None
    for args in [(2,1,3,100),(9,3,9,100),(7,1,6,100),(7,1,10,9)]:
        try: certify(*args);assert False
        except ValueError: pass
    print(f'PASS log={nlogs} endpoint={nerr} schedules={cases} receipt_mutations={5*cases} domain_refusals=4 exhausted=1')


if __name__=='__main__':
    self_test()
