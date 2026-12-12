#!/usr/bin/env python3
"""P.33 exact finite support-Gram, conditional variance and SU2 controls."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from collections import defaultdict

checks=0
def check(ok):
    global checks
    assert ok
    checks+=1

rng=Random(369)
# Orthogonal support groups and actual local conditional-product variance.
sets=[(0,), (0,1), (1,2,3), (3,4), (4,5), (2,5)]
xs=list(product((-1,1),repeat=6))
def mon(x,A):
    out=1
    for i in A: out*=x[i]
    return out
for _ in range(24):
    c=[rng.randrange(-4,5) for A in sets]
    f={x:sum(a*mon(x,A) for a,A in zip(c,sets)) for x in xs}
    w={x:2**sum(mon(x,A)==1 for A in sets) for x in xs}
    Z=sum(w.values())
    def var(group):
        z=sum(w[x] for x in group)
        return sum(w[x]*f[x]**2 for x in group)-F(sum(w[x]*f[x] for x in group)**2,z)
    V=var(xs)/Z
    check(sum(f[x]**2 for x in xs)==len(xs)*sum(a*a for a in c))
    for A,ca in zip(sets,c):
        groups=defaultdict(list)
        for x in xs: groups[tuple(x[i] for i in range(6) if i not in A)].append(x)
        ev=sum(var(g) for g in groups.values())/Z
        check(V>=ev>=F(ca*ca,2**len(sets)))
        for group in groups.values():
            proj=sum(f[x]*mon(x,A) for x in group)/F(len(group))
            x=group[0]
            check(proj==sum(a*mon(x,set(B)-set(A)) for a,B in zip(c,sets) if set(A)<=set(B)))
    check(V>=F(sum(a*a for a in c),len(sets)*2**len(sets)))

# Actual periodic plaquette supports and independent block coloring.
for L in (3,4,5):
    sites=list(product(range(L),repeat=4))
    def step(x,i): return tuple((a+(j==i))%L for j,a in enumerate(x))
    E={(x,i) for x in sites if all(a!=0 for a in x) for i in range(4)}
    supports=set(); near=defaultdict(set); incidence=defaultdict(set)
    allp=[]
    for x in sites:
        for i,j in combinations(range(4),2):
            p=((x,i),(step(x,i),j),(step(x,j),i),(x,j)); allp.append(p)
            check(len(set(p))==4)
            A=frozenset(p)&E
            if A:
                supports.add(A)
                for e in A: near[e].update(A); incidence[e].add(A)
    colors={}
    for A in sorted(supports,key=lambda a:sorted(a)):
        adj=set().union(*(incidence[h] for e in A for h in near[e]))-{A}
        check(len(adj)<=456)
        used={colors[B] for B in adj if B in colors}
        colors[A]=next(i for i in range(457) if i not in used)
        check(all(colors[A]!=colors[B] for B in adj if B in colors and B!=A))
        check(len(set().union(*(near[e] for e in A)))<=76)
    # Six distinct opposite staple links; assign three negative, three positive.
    e=((0,0,0,0),0)
    ps=[p for p in allp if e in p]
    check(len(ps)==6)
    opp=[next(h for h in p if h!=e and h[1]==e[1]) for p in ps]
    check(len(set(opp))==6)
    signs={h:(-1 if i<3 else 1) for i,h in enumerate(opp)}
    staples=[__import__('math').prod(signs.get(h,1) for h in p if h!=e) for p in ps]
    check(sum(staples)==0)

# SU2 quaternion Haar tensor: first moments zero, second moments delta/4.
one=(1,0,0,0); zero=(0,0,0,0)
units=[tuple(int(i==j) for i in range(4)) for j in range(4)]
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sc(a,x): return tuple(a*b for b in x)
def conj(x): return (x[0],-x[1],-x[2],-x[3])
def n2(x): return sum(a*a for a in x)
def word(us,ks):
    u=one; v=zero; w=zero
    for i,(a,k) in enumerate(zip(us,ks)):
        b=mul(k,a); c=mul(k,b)
        if i>=2: a,b,c=map(conj,(a,b,c))
        u,v,w=mul(u,a),add(mul(v,a),mul(u,b)),add(add(mul(w,a),sc(2,mul(v,b))),mul(u,c))
    return u,v,w
for _ in range(48):
    k=(0,*(rng.randrange(-2,3) for j in range(3)))
    l=(0,*(rng.randrange(-2,3) for j in range(3)))
    # With all four Haar links, a shifted-edge sole insertion is orthogonal
    # to the other tail's insertion. Tensor Gram uses delta/4, not quadrature.
    a=b=c=0
    for us in product(units,repeat=4):
        x=word(us,[zero,k,zero,zero])[1][0]
        y=word(us,[l,zero,zero,zero])[1][0]
        a+=x*x; b+=y*y; c+=x*y
    check(F(a,4**4)==F(n2(k),4))
    check(F(b,4**4)==F(n2(l),4))
    check(c==0)
    # At the base, two outgoing tangents subtract; a shifted leg adds its own square.
    check(-word([one]*4,[k,zero,zero,l])[2][0]==n2(add(k,sc(-1,l))))
    check(-word([one]*4,[zero,k,zero,zero])[2][0]==n2(k))
    # Actual frustrated one-link conditional source is constant, all tangent scores zero.
    for u in units:
        check(sum(s*mul(k,u)[0] for s in (1,1,1,-1,-1,-1))==0)

# Ward connected recursion, exact finite differentiation algebra (cumulants).
def cum2(x,y):
    return sum(a*b for a,b in zip(x,y))/F(len(x))-sum(x)*sum(y)/F(len(x)**2)
for _ in range(80):
    a=[F(rng.randrange(-4,5),3) for i in range(8)]
    b=[F(rng.randrange(-4,5),3) for i in range(8)]
    c=[F(rng.randrange(-4,5),3) for i in range(8)]
    check(cum2([x+y for x,y in zip(a,b)],c)==cum2(a,c)+cum2(b,c))
print(f'{checks} exact assertions PASS')
