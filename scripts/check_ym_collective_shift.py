"""Finite exact controls of site averaging, stencil budgets and conditional likelihood normalization."""
from fractions import Fraction as Q
from itertools import product
from random import Random

checks=0
def check(x):
    global checks
    assert x
    checks+=1

# Independent centered site-gauge components, allowing correlation within a tail.
# Exact second and fourth moments of Rademacher comparator.
for a in product(range(-3,4),repeat=4):
    s2=sum(x*x for x in a); s4=sum(x**4 for x in a)
    vals=[sum(x*y for x,y in zip(a,g)) for g in product((-1,1),repeat=4)]
    check(sum(v*v for v in vals)==len(vals)*s2)
    check(sum(v**4 for v in vals)==len(vals)*(3*s2*s2-2*s4))
    check(sum(v**4 for v in vals)<=3*len(vals)*s2*s2)

# Bounded overlapping local stencils: collective gradient estimate.
rng=Random(460)
for n in range(3,17):
    for _ in range(100):
        alpha=[Q(rng.randrange(-5,6),3) for i in range(n)]
        local=[[Q(rng.randrange(-5,6),7) for _ in range(3)] for i in range(n)]
        grad=[Q(0) for i in range(n)]
        for e in range(n):
            for j in range(3):grad[(e+j)%n]+=alpha[e]*local[e][j]
        check(sum(x*x for x in grad)<=3*sum(alpha[e]**2*sum(v*v for v in local[e]) for e in range(n)))

# Exact normalized conditional likelihood comparison with arbitrary positive
# original law, shifted density, and clipped surrogate (no independence).
for weights in product(range(1,4),repeat=4):
    mu=[Q(x,sum(weights)) for x in weights]
    for vals in product(range(1,4),repeat=4):
        r0=[Q(x) for x in vals]; z=sum(p*x for p,x in zip(mu,r0)); r=[x/z for x in r0]
        for cap in (Q(1,2),Q(1),Q(2)):
            t=[min(cap,x*Q(3,2) if i%2 else x*Q(2,3)) for i,x in enumerate(r)]
            err=sum(p*abs(x-y) for p,x,y in zip(mu,r,t))
            zt=sum(p*x for p,x in zip(mu,t)); norm=[x/zt for x in t]
            check(sum(p*abs(x-y) for p,x,y in zip(mu,r,norm))/2<=err)
            # W has two fibres; shifted-W weighted TV is bounded by global L1.
            wtv=Q(0); utv=Q(0); inv=Q(0)
            for fibre in ((0,1),(2,3)):
                mass=sum(mu[i] for i in fibre)
                s=sum(mu[i]*r[i] for i in fibre)/mass
                st=sum(mu[i]*t[i] for i in fibre)/mass
                tv=sum(mu[i]*abs(r[i]/s-t[i]/st) for i in fibre)/(2*mass)
                check(0<=tv<=1)
                wtv+=mass*s*tv; utv+=mass*tv; inv+=mass/s
            check(wtv<=err)
            check(utv**2<=wtv*inv)
print(f'{checks} exact assertions PASS')
