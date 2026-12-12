#!/usr/bin/env python3
"""Independent public coherent-wave and NS signed-moment controls."""
from fractions import Fraction as F
from random import Random

Z = (F(0), F(0))
ZERO = (Z, Z, Z)


def add(x, y):
    return tuple((a+c, b+d) for (a,b),(c,d) in zip(x,y))


def scale(w, x):
    return tuple((w*a,w*b) for a,b in x)


def rot(x):
    return x[2],x[0],x[1]


def total(xs):
    t = ZERO
    for x in xs:
        t = add(t,x)
    return t


def expand(w, xs):
    l,m,r = w
    return [v for x in xs for v in (scale(l,x),scale(m,rot(x)),scale(r,rot(rot(x))))]


def mix(w, x):
    l,m,r = w
    return add(scale(l,x),add(scale(m,rot(x)),scale(r,rot(rot(x)))))


def mass(x):
    return tuple(a*a+b*b for a,b in x)


def law(x):
    v = mass(x)
    return tuple(t/sum(v) for t in v) if sum(v) else None


def cross(x,y):
    return 2*(x[0]*y[0]+x[1]*y[1])


def moment(rows):
    n=sr=sw=srw=F(0)
    for r,w in rows:
        n,sr,sw,srw=n+1,sr+r,sw+w,srw+r*w
    return n*srw-sr*sw


def pairs(rows):
    return sum(((r-s)*(w-v) for i,(r,w) in enumerate(rows) for s,v in rows[i+1:]),F(0))


def main():
    rng=Random(61)
    q=lambda: F(rng.randrange(-4,5),rng.randrange(1,5))
    checks=stages=cells=0
    for _ in range(144):
        xs=[tuple((q(),q()) for _ in range(3)) for _ in range(rng.randrange(0,4))]
        t=total(xs)
        n=len(xs)
        for i in range(rng.randrange(0,6)):
            w=(q(),q(),q())
            xs=expand(w,xs)
            t=mix(w,t)
            u=total(xs)
            assert u==t
            assert mass(u)==mass(t)
            assert law(u)==law(t)
            assert len(xs)==n*3**(i+1)
            assert mix(w,rot(t))==rot(mix(w,t))
            assert rot(rot(rot(t)))==t
            a,b,c=t
            assert sum(v*v for v in (a[0]+b[0]+c[0],a[1]+b[1]+c[1]))==sum(mass(t))+cross(a,b)+cross(b,c)+cross(c,a)
            rows=list(zip((q(),q(),q()),(cross(a,b),cross(b,c),cross(c,a))))
            assert moment(rows)==pairs(rows)
            checks+=8
            stages+=1
            cells+=len(xs)
    for n in range(65):
        for _ in range(5):
            rows=[(q(),q()) for _ in range(n)]
            assert moment(rows)==pairs(rows)
            checks+=1
    # A rational orthogonal circulant: preserve total mass, not its distribution.
    w=(F(-1,3),F(2,3),F(2,3))
    a=((F(1),F(0)),(F(1),F(0)),Z)
    b=((F(1),F(0)),(F(-1),F(0)),Z)
    assert mass(a)==mass(b) and law(a)==law(b)
    assert law(mix(w,a))!=law(mix(w,b))
    assert sum(mass(mix(w,a)))==sum(mass(a))
    assert sum(mass(mix(w,b)))==sum(mass(b))
    assert law(rot(a))!=law(a)
    assert law(ZERO) is None
    assert total([a,scale(F(-1),a)])==ZERO
    checks+=7
    # Two equal marginals can hide different joint laws.
    diagonal=(F(1,2),F(0),F(0),F(1,2))
    anti=(F(0),F(1,2),F(1,2),F(0))
    marginal=lambda p: (p[0]+p[1],p[2]+p[3],p[0]+p[2],p[1]+p[3])
    assert marginal(diagonal)==marginal(anti) and diagonal!=anti
    checks+=1
    # Compressed-only depth control; direct 3x3 application has same order cost.
    t=a
    for _ in range(64):
        t=mix(w,t)
    assert t==a  # circulant reflection squares to identity
    checks+=1
    print(f'PASS {checks} exact assertions; {stages} coherent stages; {cells} expanded path entries visited; 325 moment fixtures; phase, label, zero-mass and joint-law controls')
    print(f'64-stage compressed-only: 3 complex cells; 3^64={3**64} reference path entries derived, not allocated; 576 real-scalar/complex multiplies, 384 complex additions; ordinary 3x3 baseline same order')


if __name__=='__main__':
    main()
