"""Exact finite controls for bridge stabilizers and signed swap clusters."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

T=((0,1,2,3),(1,4,3,6),(2,7,4,1),(3,2,5,4))
def mul(a,b): return (T[a%4][b%4]+4*((a//4)^(b//4)))%8
def inv(a): return a if a%4==0 else (a+4)%8
def word(*xs):
    z=0
    for x in xs: z=mul(z,x)
    return z

def run():
    checks=0
    E=[(0,1),(1,2),(2,0)]
    H=list(product(range(8),repeat=3)); k=[9,3,3,3,1,3,3,3]
    def wt(A,B,h): return prod(k[word(a,h[v],inv(b),inv(h[u]))] for (u,v),a,b in zip(E,A,B))
    def stab(A): return [a for a in H if all(mul(x,a[v])==mul(a[u],x) for (u,v),x in zip(E,A))]
    for A,B in [([0,0,0],[0,0,0]),([1,2,3],[0,0,1]),([1,2,0],[2,1,3])]:
        Ap=A.copy(); Bp=B.copy(); Ap[0]=4; Bp[1]=5
        L,R=stab(A),stab(B); w={h:wt(A,B,h) for h in H}; Z=sum(w.values())
        ra={h:Q(wt(Ap,B,h),w[h]) for h in H}; rb={h:Q(wt(A,Bp,h),w[h]) for h in H}
        pa={h:sum(ra[tuple(mul(x,y) for x,y in zip(a,h))] for a in L)/len(L) for h in H}
        pb={h:sum(rb[tuple(mul(x,inv(y)) for x,y in zip(h,b))] for b in R)/len(R) for h in H}
        for h in H:
            for a in L:
                hh=tuple(mul(x,y) for x,y in zip(a,h)); assert w[h]==w[hh] and rb[h]==rb[hh]; checks+=1
            for b in R:
                hh=tuple(mul(x,inv(y)) for x,y in zip(h,b)); assert w[h]==w[hh] and ra[h]==ra[hh]; checks+=1
        def mean(f): return sum(w[h]*f[h] for h in H)/Z
        assert mean(ra)==mean(pa) and mean(rb)==mean(pb); checks+=1
        assert sum(w[h]*ra[h]*rb[h] for h in H)==sum(w[h]*pa[h]*pb[h] for h in H); checks+=1
        assert mean({h:pa[h]**2 for h in H})<=mean({h:ra[h]**2 for h in H}); checks+=1
    # Signed parity-edge activation, including frustrated triangles and branching.
    rng=Random(20261206); E=[(0,1),(1,2),(2,0),(1,3),(3,4)]
    for trial in range(48):
        factors=[(Q(rng.randrange(1,9)),Q(rng.randrange(1,9))) for e in E]
        lo=[min(f) for f in factors]; hi=[max(f) for f in factors]
        p=[1-l/h for l,h in zip(lo,hi)]
        Z=Q(0); corr=Q(0); active_corr=Q(0); connected=Q(0)
        for x in product(range(2),repeat=5):
            vals=[f[x[u]^x[v]] for f,(u,v) in zip(factors,E)]; w=prod(vals); Z+=w; ch=(-1)**(x[0]^x[4]); corr+=w*ch
            for bits in product(range(2),repeat=len(E)):
                v=prod((a-l if b else l) for a,l,b in zip(vals,lo,bits))
                if not v: continue
                seen={0}
                for _ in range(5):
                    for (i,j),b in zip(E,bits):
                        if b and (i in seen or j in seen): seen.update([i,j])
                if 4 in seen: connected+=v; active_corr+=v*ch
        assert corr==active_corr; checks+=1
        assert abs(corr)<=connected; checks+=1
        # two simple paths 0-1-3-4 and 0-2-1-3-4
        assert connected<=Z*(p[0]*p[3]*p[4]+p[2]*p[1]*p[3]*p[4]); checks+=1
    print(f'{checks} exact assertions PASS')
if __name__=='__main__': run()
