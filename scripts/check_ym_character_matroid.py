#!/usr/bin/env python3
"""Exact signed replica character-block controls; no Wilson Haar integration."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random


def parity(x): return x.bit_count() & 1


def blocks(rows):
    # Basis coefficients are tracked in the original independent-row indexing.
    piv = {}; basis = []; coords = []
    def reduce(x):
        c = 0
        while x and x.bit_length()-1 in piv:
            r, a = piv[x.bit_length()-1]; x ^= r; c ^= a
        return x, c
    for row in rows:
        if not row: raise ValueError('constant rows must be removed')
        x,c=reduce(row)
        if x:
            b=1<<len(basis); basis.append(row); piv[x.bit_length()-1]=(x,c^b); c=b
        coords.append(c)
    parent=list(range(len(basis)))
    def root(i):
        while parent[i]!=i: i=parent[i]
        return i
    for c in coords:
        ids=[i for i in range(len(basis)) if c>>i&1]
        for i in ids[1:]: parent[root(i)]=root(ids[0])
    groups={}
    for j,c in enumerate(coords):groups.setdefault(root((c&-c).bit_length()-1),[]).append(j)
    return list(groups.values()), reduce


def spectrum(rows,t):
    f={0:F(1)}
    for r,a in zip(rows,t):
        g=dict(f)
        for x,w in f.items():g[x^r]=g.get(x^r,F(0))+a*w
        f={x:w for x,w in g.items() if w}
    return f


def contracted(rows,t,u):
    groups,reduce=blocks(rows)
    x,c=reduce(u)
    if x:return F(0)
    value=F(1)
    # Each target component uniquely found in the direct sum of block spans.
    for g in groups:
        # Skip the entire block if the consumer has zero component in it.
        mask=0
        for i in g:mask|=reduce(rows[i])[1]
        if not c&mask:continue
        f=spectrum([rows[i] for i in g],[t[i] for i in g])
        # Positive unit coefficients enumerate the exact block span.
        span=spectrum([rows[i] for i in g],[F(1)]*len(g))
        v=next(v for v in span if reduce(v)[1]==(c&mask))
        assert f[0]>0
        value*=f.get(v,F(0))/f[0]
    return value


def main():
    rng=Random(369); checks=0; zeros=0; coloop=0; activation=0
    for n in range(2,8):
        pool=[i for i in range(1,1<<n) if not parity(i)]
        for trial in range(48):
            rows=[rng.choice(pool) for _ in range(rng.randrange(1,9))]
            t=[rng.choice([F(-3,4),F(-1,2),F(-1,3),F(1,3),F(1,2),F(3,4)]) for r in rows]
            vals=[]
            for x in range(1<<n):
                w=F(1)
                for r,a in zip(rows,t):w*=1+a*(-1)**parity(r&x)
                vals.append(w)
            z=sum(vals); groups,reduce=blocks(rows)
            for u in range(1<<n):
                truth=sum(w*(-1)**parity(x&u) for x,w in enumerate(vals))/z
                v=contracted(rows,t,u);assert v==truth;checks+=1
                if u and not reduce(u)[0] and not v:zeros+=1
            mandatory={g[0] for g in groups if len(g)==1}
            # Literal positive activation expansion, not an independence assumption.
            # e^(J chi)/cosh J = (1-|t|)+2|t| 1_(chi=sgn t).
            for C in (mandatory, set(sorted(mandatory)[::2])):
                num=F(0)
                for x in range(1<<n):
                    w=F(1)
                    for i,(r,a) in enumerate(zip(rows,t)):
                        chi=(-1)**parity(r&x)
                        w*= (2*abs(a) if a*chi>0 else 0) if i in C else 1+a*chi
                    num+=w
                target=F(1)
                for i in C:target*=abs(t[i])
                assert num/z==target;checks+=1;activation+=1
            for g in groups:
                if len(g)==1:
                    i=g[0];assert contracted(rows,t,rows[i])==t[i];checks+=1;coloop+=1
    # Literal 4D central star gauge: U+ = I, U- = -I on incident links.
    # Every original plaquette has even star incidence; all orientations
    # leave the two replicas related by the same central vertex gauge.
    origin=(0,0,0,0)
    def step(x,i,d=1):return tuple(a+(d if j==i else 0) for j,a in enumerate(x))
    star=[(origin,i) for i in range(4)]+[(step(origin,i,-1),i) for i in range(4)]
    ids={e:i for i,e in enumerate(star)}
    faces=set()
    for x,i in star:
        for j in range(4):
            if i!=j:
                a,b=sorted((i,j));faces.add((x,a,b));faces.add((step(x,j,-1),a,b))
    def mask(face):
        x,i,j=face;es=[(x,i),(step(x,i),j),(step(x,j),i),(x,j)]
        return sum(1<<ids[e] for e in es if e in ids)
    rows=[mask(p) for p in faces];assert all(r.bit_count()==2 for r in rows);checks+=1
    for x in range(256):
        for r in rows:
            a=(-1)**parity(x&r);b=(-1)**parity((x^255)&r)
            assert a==b;checks+=1
    S=mask((origin,0,1));E=mask((origin,2,3))
    assert not S&E;checks+=1
    # Nonempty exact obstruction, yet every local plaquette Delta is zero.
    assert not any(y&S==S and not y&E and all(not parity(y&r) for r in rows) for y in range(256));checks+=1
    # Explicit frustrated cancellation with a nonzero character in the row span.
    assert contracted([3,3],[F(1,2),F(-1,2)],3)==0;checks+=1
    print(checks,'exact controls PASS;',zeros,'signed zero supported characters;',coloop,'single-row components;',activation,'activation joint tests; central star',len(rows),'literal faces')

if __name__=='__main__':main()
