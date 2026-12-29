"""Exact scalar radius arithmetic for P.88's marked bubble, not source radii."""
from fractions import Fraction as Q

IDX = ((0,0),(1,0),(0,1),(2,0),(1,1),(2,1))
ZERO = (0,0)


def mul(a,b):
    out = {i:Q(0) for i in IDX}
    for (p,l),x in a.items():
        for (q,m),y in b.items():
            if (p+q,l+m) in out:
                out[p+q,l+m] += x*y
    return out


def radii(a):
    if set(a) != set(IDX):
        raise ValueError('all six directed caps required')
    if any(type(x) not in (int,Q) or x < 0 for x in a.values()):
        raise ValueError('nonnegative exact rational caps required')
    return {i:Q(a[i]) for i in IDX}


def marked_bubble_bound(left,right,residual):
    """Input caps in the ACTUAL base energy metric, not Euclidean centers.

    left/right: relative H jets, zero coefficient exactly 1.
    residual: sqrt(<R_i,A0^-1 R_i>) upper caps. No rounding trusted here.
    Return absolute coefficient error bounds through p^2 lambda.
    """
    left,right,e = map(radii,(left,right,residual))
    if left[ZERO] != 1 or right[ZERO] != 1:
        raise ValueError('normalized base Hessians must have cap one')
    a = mul(left,right);a[ZERO] = Q(0)
    g = {i:Q(int(i==ZERO)) for i in IDX};power = dict(g)
    for _ in range(3):
        power = mul(power,a)
        g = {i:g[i]+power[i] for i in IDX}
    return mul(mul(e,e),g)
