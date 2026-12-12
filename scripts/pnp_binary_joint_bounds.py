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

def conditional_child_bounds(lo, hi, positive_lower, positive_upper, zero_possible, child_cap, axes=None):
    """The count set is {0 if admitted} union the inherited positive slice."""
    zero=zero_possible and all(a<=0<=b for a,b in zip(lo,hi))
    positive=joint_child_bounds(lo,hi,max(1,positive_lower),positive_upper,child_cap)
    if axes is not None:
        axes=intersect_axes(axes,tuple(axis_interval(lo,hi,d) for d in (0,1)))
        zero=zero and all(a is not None and a[0]<=0<=a[1] for a in axes)
        if positive is not None:
            L,U,ml,mu=positive
            # If child d is empty, all positive mass lies on that axis.
            # Each cell supplies an exact interval of possible axis masses.
            # Their sum and the aggregate positive slice must overlap.
            L=tuple(max(L[d],int(axes[d] is None or
                    max(ml,axes[d][0])>min(mu,child_cap,axes[d][1])))
                    for d in range(2))
            ml=max(ml,sum(L))
            positive=None if ml>mu or any(a>b for a,b in zip(L,U)) else (L,U,ml,mu)
    if positive is None and not zero:
        raise AssertionError('inconsistent original mass certificate')
    return zero,positive


def axis_interval(lo,hi,empty_child):
    """Integer mass interval if the designated child has zero count."""
    if empty_child not in (0,1):raise ValueError('child')
    other=1-empty_child
    L=max(0,ceil(-Q(hi[empty_child])),ceil(Q(lo[other])/2),ceil(-Q(hi[2])))
    U=min(floor(-Q(lo[empty_child])),floor(Q(hi[other])/2),floor(-Q(lo[2])))
    return None if L>U else (L,U)

class BinaryAxisLedger:
    """Add/remove disjoint unit-weight binary cells, including exact cells."""
    def __init__(self):
        self.bad=[0,0];self.lo=[0,0];self.hi=[0,0];self.updates=0
    def account(self,c,sign):
        _,cols,_,offset,R,w,lo,hi=c
        if w!=1 or offset not in (0,1) or any(cols[i][-1] not in (0,1) for i in R) or offset+sum(cols[i][-1] for i in R)>1:
            raise ValueError('not a unit-weight binary observation')
        if sign not in (-1,1):raise ValueError('sign')
        for d in range(2):
            a=axis_interval(lo,hi,d)
            if a is None:self.bad[d]+=sign
            else:self.lo[d]+=sign*a[0];self.hi[d]+=sign*a[1]
        assert min(self.bad+self.lo+self.hi)>=0
        self.updates+=1
    def bounds(self):
        return tuple(None if self.bad[d] else (self.lo[d],self.hi[d]) for d in range(2))


def intersect_axes(a,b):
    def meet(x,y):
        if x is None or y is None:return None
        l,u=max(x[0],y[0]),min(x[1],y[1])
        return None if l>u else (l,u)
    return tuple(meet(x,y) for x,y in zip(a,b))
