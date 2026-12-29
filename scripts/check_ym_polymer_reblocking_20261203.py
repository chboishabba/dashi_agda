"""Exact connected-support geometry and reblocking budget; not a field norm proof."""
from fractions import Fraction as F
from itertools import product
from random import Random

D=4

def close(X,L):
    return {tuple(x//L for x in p) for p in X}

def adjacent(p):
    for i in range(D):
        for s in (-1,1):
            yield tuple(x+s*(j==i) for j,x in enumerate(p))

def connected(X):
    seen={next(iter(X))};todo=list(seen)
    while todo:
        for q in adjacent(todo.pop()):
            if q in X and q not in seen:
                seen.add(q);todo.append(q)
    return seen==X

def corner(L):
    return set(product((L-1,L),repeat=D))

def animal(n,rng):
    X={(0,)*D};seq=list(X)
    while len(X)<n:
        p=rng.choice(seq);q=rng.choice(list(adjacent(p)))
        if q not in X:X.add(q);seq.append(q)
    return X

def threshold(L,b):
    # L>=64: m<=16+n/2, so n>=2(16+gap) suffices.
    gap=0;w=F(1)
    while w<32*L**4:w*=b;gap+=1
    return gap,2*(16+gap)

def main():
    count=0;rng=Random(369)
    for L in (2,3,4,8,16,64,128):
        X=corner(L)
        assert connected(X) and len(X)==len(close(X,L))==16;count+=3
        # A connected nine-site set crossing the old eight-block threshold.
        Y=set(sorted(X)[:9]);assert connected(Y);count+=1
        assert len(close(Y,L))==len(Y)==9;count+=1
        for n in (1,2,8,9,16,17,32,64,129,300):
            for _ in range(3):
                X=animal(n,rng);m=len(close(X,L))
                assert connected(X);count+=1
                assert m<=n;count+=1
                assert L*m<=16*(L+2*(n-1));count+=1
                if L>=128 and n>16:assert m<n;count+=1
    for L in (64,128,256):
        for b in (F(2),F(65,64),F(9,8)):
            gap,N=threshold(L,b)
            assert F(L**4,b**gap)<=F(1,32);count+=1
            assert F(L**4,b**(gap-1))>F(1,32);count+=1
            for n in (N,N+1,N+100):
                m=16+2*(n-1)*16//L
                assert n-m>=gap;count+=1
            print('macrostep',L,'weight',b,'gap',gap,'large cutoff',N)
    print('EXACT',count,'PASS; corner obstruction and reverse-solved geometry budget')
if __name__=='__main__':main()
