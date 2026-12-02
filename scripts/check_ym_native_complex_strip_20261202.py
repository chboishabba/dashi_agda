from collections import defaultdict
from fractions import Fraction as Q
from itertools import product


def coefficients():
    offsets=list(product((0,1),repeat=4)); axes=range(4)
    def step(x,i): return tuple(v+(k==i) for k,v in enumerate(x))
    def tree(p,i): return p[i]==0 and all(p[j]==0 for j in range(i+1,4))
    def selected(p,i): return p[i]==1 and all(p[j]==0 for j in axes if j!=i)
    free=[(p,i) for p in offsets for i in axes if not tree(p,i) and not selected(p,i)]
    ids={k:i for i,k in enumerate(free)}
    out=defaultdict(int)
    for p in offsets:
        for i in axes:
            for j in range(i+1,4):
                row=defaultdict(int)
                for x,axis,sign in ((p,i,1),(step(p,i),j,1),(step(p,j),i,-1),(p,j,-1)):
                    parity=tuple(v%2 for v in x); root=tuple(v//2 for v in x)
                    if (parity,axis) in ids: row[(ids[parity,axis],root)]+=sign
                for (a,ra),va in row.items():
                    for (b,rb),vb in row.items():
                        out[a,b,tuple(y-x for x,y in zip(ra,rb))]+=va*vb
    return {k:v for k,v in out.items() if v}


def row_shift_bound(h,rho):
    row=[Q(0)]*45; col=[Q(0)]*45
    for (i,j,r),v in h.items():
        t=rho*sum(map(abs,r)); assert t<1
        # exp(t)-1 <= t/(1-t) by the nonnegative power series.
        bound=abs(v)*t/(1-t)
        row[i]+=bound; col[j]+=bound
    return max(row),max(col)


def main():
    h=coefficients(); assert len(h)==673
    for (i,j,r),v in h.items(): assert h[j,i,tuple(-x for x in r)]==v
    a,b=Q(1,48),Q(24)
    # Find largest grid width k/100000 satisfying the analytic perturbation bound.
    lo,hi=0,10000
    while hi-lo>1:
        k=(lo+hi)//2
        if max(row_shift_bound(h,Q(k,100000)))<=a/2: lo=k
        else: hi=k
    rho=Q(lo,100000); assert rho>0
    row,col=row_shift_bound(h,rho)
    assert row==col and row<=a/2
    assert max(row_shift_bound(h,Q(lo+1,100000)))>a/2
    theta=1-a/(2*b)
    print('Laurent coefficients:',len(h))
    print('certified strip rho:',rho,'row/column bound:',row,'target:',a/2)
    print('Neumann contraction:',theta)
    # Bound inverse derivative polynomial errors on half-strip for orders 0..2.
    for n in (10000,20000,40000):
        err=Q(2)/a*theta**(n+1)
        print(n,'inverse error',float(err),'second Taylor coefficient error',float(err/(rho/2)**2))
    print('PASS exact native strip/inverse-only certificate; full loop sign not computed')

if __name__=='__main__': main()
