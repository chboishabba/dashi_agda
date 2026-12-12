"""Exact integer consumer of existing binary signed contrast intervals."""
from fractions import Fraction as Q
from math import ceil, floor

def joint_child_bounds(lo, hi, parent_lower=0, parent_upper=None, child_cap=None):
    """Exact integer extrema of the binary contrast interval box; None if empty."""
    lo, hi = tuple(map(Q,lo)), tuple(map(Q,hi))
    if len(lo)!=3 or len(hi)!=3 or any(a>b for a,b in zip(lo,hi)):
        raise ValueError('contrast intervals')
    ml=max(0,parent_lower,ceil(-hi[2])); mu=floor(-lo[2])
    if parent_upper is not None: mu=min(mu,parent_upper)
    if child_cap is not None:
        if child_cap<0: raise ValueError('child cap')
        mu=min(mu,2*child_cap)
    extrema=[]
    for r in range(3):
        t0=ceil(Q(ml-r,3)); t1=floor(Q(mu-r,3))
        L=[(0,0),(1,ceil((lo[0]+r)/3)),(2,ceil((2*r-hi[1])/3))]
        U=[(3,r),(1,floor((hi[0]+r)/3)),(2,floor((2*r-lo[1])/3))]
        if child_cap is not None:
            L.append((3,r-child_cap)); U.append((0,child_cap))
        for p,c in L:
            for q,d in U:
                k=p-q; v=d-c
                if k>0: t1=min(t1,v//k)
                elif k<0: t0=max(t0,ceil(Q(v,k)))
                elif v<0: t1=t0-1; break
            if t0>t1: break
        if t0>t1: continue
        low=lambda t:max(p*t+c for p,c in L)
        high=lambda t:min(p*t+c for p,c in U)
        m0,m1=3*t0+r,3*t1+r
        extrema.append((low(t0),m0-high(t0),high(t1),m1-low(t1),m0,m1))
    if not extrema: return None
    return ((min(e[0] for e in extrema),min(e[1] for e in extrema)),
            (max(e[2] for e in extrema),max(e[3] for e in extrema)),
            min(e[4] for e in extrema),max(e[5] for e in extrema))

def safe_direction(bounds):
    if bounds is None:return None
    L,U,ml,mu=bounds
    return max(range(2),key=lambda j:(L[j],-j)) if max(L)>0 else None

def conditional_child_bounds(lo, hi, positive_lower, positive_upper, zero_possible, child_cap):
    """The count set is {0 if admitted} union the inherited positive slice."""
    zero=zero_possible and all(a<=0<=b for a,b in zip(lo,hi))
    positive=joint_child_bounds(lo,hi,max(1,positive_lower),positive_upper,child_cap)
    if positive is None and not zero:
        raise AssertionError('inconsistent original mass certificate')
    return zero,positive
