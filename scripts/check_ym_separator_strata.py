#!/usr/bin/env python3
"""P.26 finite geometry, gauge orientation and block comparison controls."""
from fractions import Fraction as F
from itertools import product, permutations
from math import prod

checks=0
def check(x):
    global checks
    assert x
    checks+=1

# Exact open strata and closed cell incidence, including a short periodic seam.
for L,d in ((7,3),(8,3),(9,4),(10,3),(11,5)):
    planes=list(range(0,L,d))
    intervals=[tuple((p+j)%L for j in range((planes[i+1] if i+1<len(planes) else L)-p+1)) for i,p in enumerate(planes)]
    tags={p:('p',i) for i,p in enumerate(planes)}
    for i,I in enumerate(intervals):
        for x in I[1:-1]: tags[x]=('i',i)
    def tag(x): return tuple(tags[t] for t in x)
    def retained(x): return any(t in planes for t in x)
    def cells(x): return {tuple(c) for c in product(*[[i for i,I in enumerate(intervals) if t in I] for t in x])}
    for x in product(range(L),repeat=4):
        check(len(cells(x))==2**sum(t in planes for t in x))
        for i in range(4):
            for j in range(i+1,4):
                y=tuple((t+(k==i))%L for k,t in enumerate(x)); z=tuple((t+(k==j))%L for k,t in enumerate(x))
                check(bool(cells(x)&cells(y)&cells(z)))
    for cell in product(intervals,repeat=4):
        ts={tag(x) for x in product(*cell) if retained(x)}
        check(len(ts)<=80)

# Gauge bridge obstruction: two loop holonomies joined by one bridge.
# In S3, trace of the permutation representation of a b c b^-1
# is gauge invariant, and varies with bridge b even if a,c fixed.
G=list(permutations(range(3)))
e=tuple(range(3))
def mul(a,b): return tuple(a[b[i]] for i in range(3))
def inv(a): return tuple(a.index(i) for i in range(3))
def tr(a): return sum(i==a[i] for i in range(3))
def obs(a,b,c): return tr(mul(mul(mul(a,b),c),inv(b)))
a=(1,0,2); c=a
check(len({obs(a,b,c) for b in G})>1)
for a,b,c,g,h in product(G,repeat=5):
    check(obs(mul(mul(g,a),inv(g)),mul(mul(g,b),inv(h)),mul(mul(h,c),inv(h)))==obs(a,b,c))

# Actual periodic finite nonproduct spin law, block refresh comparison.
L=6; states=list(product((0,1),repeat=L)); blocks=[frozenset((0,1)),frozenset((2,3)),frozenset((4,5))]
for weights in ((1,3,2,5),(8,1,1,8),(1,1,1,1)):
    raw=[prod(weights[2*x[i]+x[(i+1)%L]] for i in range(L)) for x in states]; mu=[F(v,sum(raw)) for v in raw]
    def var(f,U):
        ext=sorted(set(range(L))-set(U)); mass={}; mom={}
        for x,w,v in zip(states,mu,f):
            k=tuple(x[i] for i in ext); mass[k]=mass.get(k,0)+w; mom[k]=mom.get(k,0)+w*v
        return sum(w*v*v for w,v in zip(mu,f))-sum(mom[k]**2/mass[k] for k in mass)
    for n in (3,4,5,6):
        cubes=[frozenset((i+j)%L for j in range(n)) for i in range(L)]
        K=max(sum(b<=V for b in blocks) for V in cubes)
        for mask in range(1<<L):
            f=[F((-1)**sum(x[i] for i in range(L) if mask>>i&1)) for x in states]
            block=sum(var(f,b) for b in blocks); cube=sum(var(f,V) for V in cubes)/n
            check(K*n*cube>=(n-1)*block)
    # exact TV vs ratio-range bound, avoiding square roots.
    for b in blocks:
        ext=sorted(set(range(L))-b); vals=list(product((0,1),repeat=len(b))); laws=[]
        for y in product((0,1),repeat=len(ext)):
            z=[]
            for v in vals:
                x=[0]*L
                for i,t in zip(ext,y):x[i]=t
                for i,t in zip(sorted(b),v):x[i]=t
                z.append(F(prod(weights[2*x[i]+x[(i+1)%L]] for i in range(L))))
            laws.append([v/sum(z) for v in z])
        for p,q in product(laws,repeat=2):
            ratios=[v/w for v,w in zip(p,q)]; R=max(ratios)/min(ratios); tv=sum(abs(v-w) for v,w in zip(p,q))/2
            check((1+tv)**2<=R*(1-tv)**2)

# Single retained-only plaquette: changing either neighboring block gives
# a nonzero mixed log weight of 4 beta in the Z2 sign comparator.
for b,c in product((-1,1),repeat=2):
    for which in (0,1):
        def energy(x,y):return 1-x*(y if which==0 else b)*(c if which==0 else y)
        check(abs(energy(1,1)+energy(-1,-1)-energy(1,-1)-energy(-1,1))==4)
# Short-slab conditional mark norm: tensor-product gapped transfer can
# have an exponentially large normalization ratio, despite fixed gap.
P=[[F(3,4),F(1,4)],[F(1,4),F(3,4)]]
P3=[[F(9,16),F(7,16)],[F(7,16),F(9,16)]]
Z2=F(5,4); Z4=F(17,16)
for D in range(1,33):
    A2=F(2)**D # A is 1 on pairs opposite in every coordinate
    reflected=A2/Z2**D
    conditional=A2*(P3[0][1]/P[0][1])**D/Z4**D
    check(conditional/reflected==F(35,17)**D)
    check(conditional/reflected>2**D)
print(f'P26 exact finite controls: {checks} PASS')
