#!/usr/bin/env python3
"""Johl Brown / DASHI, agent-assisted receiver controls.
Zhou arXiv:2611.38525v1, Lemma 7.19, Theorem 7.21, eq. (39);
PEqualNP Search.lean a4d76e17; classical CAT(0) product / simplex geometry.
Exact finite integer controls, not a native kernel or circuit lower-bound proof.
"""
import itertools, json, random


def bits(n, w):
    return [(n >> i) & 1 for i in range(w)]


def fixed_formula(X, Y, z, h):
    """Zhou's sign convention: 0 positive, 1 negative; name is fixed-width."""
    return [(0, [0] + bits(j,h) + bits(x,h)) for j,x in X] + [
        (1, [0] + bits(j,h) + bits(y,h) if z[j] else [1] + bits(j,h) + [0]*h)
        for j,y in enumerate(Y)]


def sparse_encode(F):
    """Append an always-one high digit; polarity in Search is true=positive."""
    return [b for sign,name in F for b in [1,1-sign] + [v for digit in name+[1] for v in (1,digit)] + [0,1,0,0]]


def sparse_parse(w):
    out=[]
    i=0
    while i<len(w):
        assert w[i]==1
        sign=1-w[i+1]; i+=2; name=[]
        while w[i]==1:
            name.append(w[i+1]); i+=2
        assert name and name[-1]==1 and w[i:i+4]==[0,1,0,0]
        i+=4; out.append((sign,name))
    return out


def units(F):
    p={tuple(n) for s,n in F if s==0}
    m={tuple(n) for s,n in F if s==1}
    return int(not p&m)


def check(X,Y,h):
    n=2**h
    M=2*n*(2*h+2)
    L=2*M+6*(2*n)
    terms=0; total=0
    for z in itertools.product((0,1),repeat=n):
        F=fixed_formula(X,Y,z,h)
        w=sparse_encode(F)
        assert len(w)==L
        G=sparse_parse(w)
        assert G==[(s,ns+[1]) for s,ns in F]
        assert units(F)==units(G)
        total+=(-1)**sum(z)*units(G); terms+=1
    tag=int(sorted(X)==list(enumerate(Y)))
    assert total==tag
    assert total%2==tag
    return terms,tag


def campaign():
    counts={'tag_cases':0,'selector_terms':0,'positive':0,'product_pairs':0,'simplex_pairs':0}
    def run(X,Y,h):
        t,p=check(X,Y,h)
        counts['tag_cases']+=1; counts['selector_terms']+=t; counts['positive']+=p
    for X in itertools.product(itertools.product(range(2),repeat=2),repeat=2):
        for Y in itertools.product(range(2),repeat=2):run(X,Y,1)
    rng=random.Random(69001)
    for h in (2,3):
        n=2**h
        for _ in range(32):
            Y=[rng.randrange(n) for _ in range(n)]
            X=list(enumerate(Y)); rng.shuffle(X); run(X,Y,h)
            X[rng.randrange(n)]=(rng.randrange(n),rng.randrange(n)); run(X,Y,h)
    # Squared exact distances in the product of two stars plus a line.
    # Scale radial and line coordinates by 2 to avoid halves.
    for m in range(2,17):
        pts=list(itertools.product(range(2),range(m)))
        for A in range(1,9):
            for extra in range(9):
                for g,i in pts:
                    for k,j in pts:
                        u=((i,A) if g==0 else (0,0), (i,A) if g==1 else (0,0), extra if g==0 else -extra)
                        v=((j,A) if k==0 else (0,0), (j,A) if k==1 else (0,0), extra if k==0 else -extra)
                        def tree_dist(x,y):
                            return abs(x[1]-y[1]) if x[0]==y[0] else x[1]+y[1]
                        z=tree_dist(u[0],v[0])**2+tree_dist(u[1],v[1])**2+(u[2]-v[2])**2
                        # Independent closed-form target in scaled coordinates.
                        want=0 if (g,i)==(k,j) else (2*A)**2 if g==k else 2*A*A+(2*extra)**2
                        assert z==want; counts['product_pairs']+=1
        # scaled squared Hilbert threshold: m*B^2 >= (m-1)*A^2.
        # explicit simplex coordinates scaled by 2m: first and second blocks.
        for g,i in pts:
            for k,j in pts:
                u=[(m*int(t==i)-1) if b==g else 0 for b,t in pts]
                v=[(m*int(t==j)-1) if b==k else 0 for b,t in pts]
                z=sum((x-y)**2 for x,y in zip(u,v))
                assert z==(0 if (g,i)==(k,j) else 2*m*m if g==k else 2*m*(m-1))
                counts['simplex_pairs']+=1
    return counts


if __name__=='__main__': print(json.dumps(campaign(),sort_keys=True))
