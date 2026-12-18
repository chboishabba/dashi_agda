"""Exact five-adic carry packets for the existing monomial fibre pullback.
Preserve bounded residue families; prune only certified zero coefficients.
The original forward replay remains responsible for signed cancellation.
"""
from math import comb, factorial
from random import Random


def valuation(n,p=5):
    if n==0:raise ValueError('zero valuation')
    k=0
    while n%p==0:n//=p;k+=1
    return k


def carry_packets(lo,hi,j,a,u,budget,p=5,stats=None):
    """Yield (range, lower valuation) of nonzero carry families mod p^budget.
    Coefficient = (t)_j * binom(a+j,j) * u^(t-j), t>=j.
    Every omitted t has coefficient zero modulo p^budget. Families with a
    fixed valuation are kept as a range, not as a list of exponent tuples.
    """
    if stats is None:stats={}
    def count(k,n=1):stats[k]=stats.get(k,0)+n
    lo=max(lo,j)
    if hi<lo:return
    fixed=valuation(comb(a+j,j),p)
    if budget<=fixed+valuation(factorial(j),p):count('pruned',hi-lo+1);return
    if not u:
        count('pruned',hi-lo+1-int(lo<=j<=hi));hi=min(hi,j)
    uv=valuation(u,p) if u else 0
    if uv:
        end=j+(budget-1-fixed-valuation(factorial(j),p))//uv
        count('pruned',max(0,hi-max(lo-1,end)));hi=min(hi,end)
    if hi<lo:return
    def visit(r,m,d):
        first=lo+(r-lo)%m
        if first>hi:return
        seq=range(first,hi+1,m);count('nodes')
        vals=[d if (r-i)%m==0 else valuation(r-i,p) for i in range(j)]
        lower=fixed+max(sum(vals),valuation(factorial(j),p))+uv*(first-j)
        if lower>=budget:count('pruned',len(seq));return
        # For unit u, a residue packet with all falling factors resolved has
        # constant valuation. For nonunits use the last member as upper bound.
        exact=all(v<d for v in vals)
        if exact and fixed+sum(vals)+uv*(seq[-1]-j)<budget:
            count('packets');count('retained',len(seq));yield seq,lower;return
        if len(seq)==1:
            t=first
            v=fixed+sum(valuation(t-i,p) for i in range(j))+uv*(t-j)
            if v>=budget:count('pruned');return
            count('packets');count('retained');yield seq,v;return
        for k in range(p):yield from visit(r+k*m,m*p,d+1)
    yield from visit(0,1,0)


def check():
    rng=Random(369);checks=0;stats={}
    for p in (2,3,5):
        for _ in range(600):
            lo=rng.randrange(30);hi=lo+rng.randrange(120);j=rng.randrange(12)
            a=rng.randrange(12);u=rng.randrange(-5,6);N=rng.randrange(1,6)
            got={t for seq,_ in carry_packets(lo,hi,j,a,u,N,p,stats) for t in seq}
            want={t for t in range(max(j,lo),hi+1) if comb(t,j)*factorial(j)*comb(a+j,j)*u**(t-j)%p**N}
            assert got==want;checks+=1
    sample={};R=list(carry_packets(0,10**9-1,1,0,1,1,5,sample))
    assert len(R)==4 and sum(len(r) for r,_ in R)==800000000
    print('PASS',checks,'exact packet comparisons',stats)
    print('billion-address control:',sample,'retained as',len(R),'ranges')

if __name__=='__main__':check()
