"""Finite exact crosswalk controls; not a proof-kernel receipt."""
from itertools import product, combinations

V = list(product((-1, 0, 1), repeat=2))

def neg(x):
    return tuple(-a for a in x)

def add(x, y):
    return tuple((a+b+1)%3-1 for a,b in zip(x,y))

def orbit(x):
    return min(x, neg(x))

def mask(x):
    return tuple(int(a != 0) for a in x)

def coarse(x):
    a,b=x
    t=(a,b,0)
    _,m,h=sorted(t)
    g=h-m
    return ((g,0),(0,g),(-g,-g))[t.index(h)]

def probes(x):
    return coarse(x),coarse(neg(x))

def unordered(x):
    return tuple(sorted(probes(x)))

def sat(X, obs):
    keys={obs(x) for x in X}
    return {x for x in V if obs(x) in keys}

assert len({orbit(x) for x in V}) == 5
assert len({mask(x) for x in V}) == 4
assert len({probes(x) for x in V}) == 9
assert len({coarse(x) for x in V}) == 4
for x,y in product(V, repeat=2):
    assert (unordered(x)==unordered(y)) == (orbit(x)==orbit(y))
    if orbit(x)==orbit(y):
        assert mask(x)==mask(y)
    u,v=probes(x)
    assert tuple(a-b for a,b in zip(u,v))==x
for t in V:
    if t!=(0,0):
        assert len({(orbit(x),orbit(add(x,t))) for x in V})==9

def shell(X):
    return sat(X,coarse) & sat(X,lambda x:coarse(neg(x)))

strict=0
for bits in product((False,True),repeat=9):
    X={x for x,b in zip(V,bits) if b}
    S=shell(X)
    assert X<=S and shell(S)==S and S<=sat(X,coarse)
    assert shell({neg(x) for x in X})=={neg(x) for x in S}
    assert sat(X,orbit)=={neg(x) for x in sat({neg(y) for y in X},orbit)}
    strict+=S!=X
print('PASS 81 pair comparisons, 8 nonzero translation probes, 512 subset closures; strict shell enlargements:',strict)
print('counts: coarse / ordered pair / unordered pair / coordinate support =',len(set(map(coarse,V))),len(set(map(probes,V))),len(set(map(unordered,V))),len(set(map(mask,V))))
