"""Exact offset geometry and same-law covariance controls; no Wilson gap test."""
from fractions import Fraction as Q
from itertools import product, combinations

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1


def planes(L, b, o):
    return {(p + o) % L for p in range(0, L, b)}


def offsets(L, b, w, q):
    base = planes(L, b, 0)
    forbidden = {(p-r+t) % L for p in base for r in base
                 for t in range(-w, w+1)}
    result = []
    for o in range(L):
        if all((o-r) % L not in forbidden for r in result):
            result.append(o)
            if len(result) == q:
                return result
    raise ValueError('insufficient geometric buffer')


def mask(families, support):
    return frozenset(j for j, p in enumerate(families) if p & support)


# Literal cyclic planes, including shortened final gaps and wrapped stencils.
for L, b, w, q in [(60, 20, 1, 3), (67, 31, 2, 3),
                   (251, 110, 2, 5), (1200, 500, 3, 9)]:
    m = (L+b-1)//b
    check((q-1)*(2*m-1)*(2*w+1) < L)
    os = offsets(L, b, w, q)
    fs = [planes(L,b,o) for o in os]
    for a, c in combinations(fs, 2):
        check(all((x-y)%L not in {t%L for t in range(-w,w+1)}
                  for x in a for y in c))
    for x in range(L):
        st = {(x+t)%L for t in range(w+1)}
        check(len(mask(fs,st)) <= 1)
    # Each fixed word is a union of at most r local stencils. Pair masks
    # occupy at most q-1 labels, so a common safe offset is available.
    r = (q-1)//2
    stencils = [{(x+t)%L for t in range(w+1)}
                for x in range(0,L,max(1,L//19))]
    for i, left in enumerate(stencils):
        u = set().union(*(stencils[(i+j)%len(stencils)] for j in range(r)))
        for k in range(len(stencils)):
            v = set().union(*(stencils[(k+2*j)%len(stencils)] for j in range(q-1-r)))
            bad = mask(fs,u)|mask(fs,v)
            check(len(bad) <= q-1)
            j = min(set(range(q))-bad)
            check(not fs[j] & (u|v))

# Four-dimensional coordinate masks: coordinatewise choices, not one
# common diagonal offset index. This catches the 1D-to-4D union mistake.
for i in range(3**4):
    a = [(i//3**k)%3 for k in range(4)]
    for j in range(3**4):
        c = [(j//3**k)%3 for k in range(4)]
        safe = [min(set(range(3))-{x,y}) for x,y in zip(a,c)]
        check(all(z!=x and z!=y for x,y,z in zip(a,c,safe)))

# One original strictly positive cyclic Ising law. Each safe separator
# cuts the cycle into distinct cells for the two fixed support intervals.
L,b=8,4
fs=[planes(L,b,o) for o in offsets(L,b,0,3)]
xs=list(product((-1,1),repeat=L))
ws=[3**sum(x[i]==x[(i+1)%L] for i in range(L)) for x in xs]
Z=sum(ws)

def mean(f):
    return Q(sum(w*f(x) for x,w in zip(xs,ws)),Z)


def cov(f,g):
    return mean(lambda x:f(x)*g(x))-mean(f)*mean(g)


def transported(f,g,S):
    bins={}
    for x,w in zip(xs,ws):
        key=tuple(x[i] for i in sorted(S))
        s,u,v,t=bins.get(key,(0,0,0,0))
        bins[key]=(s+w,u+w*f(x),v+w*g(x),t+w*f(x)*g(x))
    check(all(t*s==u*v for s,u,v,t in bins.values()))
    return sum(Q(u*v,s*Z) for s,u,v,t in bins.values())-mean(f)*mean(g)

left=[(0,2),(1,-3)]
right=[(4,5),(5,7)]
# Group by full mask, not by individual monomial. Sum original calibrated
# weights without absolute values or clipping, then transport each pair.
for scale in (1,10**3,10**6):
    Lg,Rg={},{}
    for site,c in left:
        Lg.setdefault(mask(fs,{site}),[]).append((site,c*scale))
    for site,c in right:
        Rg.setdefault(mask(fs,{site}),[]).append((site,c*scale))
    def mark(terms):
        return lambda x:sum(c*x[site] for site,c in terms)
    original=cov(mark([(i,c*scale) for i,c in left]),mark([(i,c*scale) for i,c in right]))
    total=Q(0)
    for a,lt in Lg.items():
        for c,rt in Rg.items():
            S=fs[min(set(range(3))-(a|c))]
            check(not S & {i for i,_ in lt+rt})
            pair=transported(mark(lt),mark(rt),S)
            check(pair==cov(mark(lt),mark(rt)))
            total+=pair
    check(total==original)
    check(original!=0)  # direct-free does not imply decorrelation

# Fewer than r+s+1 offsets need not leave any common safe choice.
check(not (set(range(2))-{0,1}))
# The actual signed time decrement: choose a single separator for BOTH
# placements before subtracting. The mask of the shifted mark is retained.
L,b=12,4
fs=[planes(L,b,o) for o in offsets(L,b,0,4)]
xs=list(product((-1,1),repeat=L))
ws=[3**sum(x[i]==x[(i+1)%L] for i in range(L)) for x in xs]
Z=sum(ws)
for scale in (1,10**3,10**6):
    left=[(0,2*scale),(1,-3*scale)]
    right=[(5,5*scale),(6,7*scale)]
    Lg,Rg={},{}
    for site,c in left:
        Lg.setdefault(mask(fs,{site}),[]).append((site,c))
    for site,c in right:
        signature=(mask(fs,{site}),mask(fs,{site+1}))
        Rg.setdefault(signature,[]).append((site,c))
    shifted=lambda terms:[(i+1,c) for i,c in terms]
    original=cov(mark(left),mark(right))-cov(mark(left),mark(shifted(right)))
    total=Q(0)
    for a,lt in Lg.items():
        for (c,d),rt in Rg.items():
            S=fs[min(set(range(4))-(a|c|d))]
            check(not S & {i for i,_ in lt+rt+shifted(rt)})
            first=transported(mark(lt),mark(rt),S)
            second=transported(mark(lt),mark(shifted(rt)),S)
            check(first-second==cov(mark(lt),mark(rt))-cov(mark(lt),mark(shifted(rt))))
            total+=first-second
    check(total==original)
    check(original!=0)
print(f'{checks} exact assertions PASS')
