"""Classical valuations, S3 cross-ratio action, cubic graph edge colouring.
DASHI: original dialectic/trialectic/pants roles and distinct-paint relation.
Finite diagnostic, not ABC or an identification of physical pants.
"""
from fractions import Fraction as F
from itertools import product, permutations
from math import gcd
from sympy import primerange

def vp(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e

def chart(t):
    return (t,1-t,1/t,1/(1-t),t/(t-1),(t-1)/t)

def main():
    ps=list(primerange(2,81)); triples=checks=0
    for c in range(2,81):
        for a in range(1,c):
            b=c-a
            if gcd(a,b)!=1: continue
            triples+=1
            t=F(a,c)
            def primitive_height(x): return max(abs(x.numerator),abs(x.denominator),abs(x.numerator-x.denominator))
            assert all(primitive_height(x)==c for x in chart(t))
            for p in ps:
                A,B,C=map(lambda n:vp(n,p),(a,b,c)); x,y=A-C,B-C
                assert sum(e>0 for e in (A,B,C))<=1
                assert (x,y) in [(0,0),(A,0),(0,B),(-C,-C)]
                assert (x-y)+y-x==0
                assert ((x!=0 or y!=0)==(A+B+C>0))
                if p==2: assert sum(e>0 for e in (A,B,C))==1
                checks+=1
    # identical complete valuation boundary (up to ignored sign) does not imply signed additive face
    assert (1+2==3) and (1-2!=3)
    # Same prime-2 valuations and exact pairwise ratio closure, different addition.
    assert tuple(vp(n,2) for n in (1,2,3))==tuple(vp(n,2) for n in (1,2,5))
    assert F(1,2)*F(2,5)*F(5,1)==1 and 1+2!=5
    # Signed circulation on triangular prism. Top and bottom oriented oppositely.
    edges=[(0,1,1),(1,2,3),(2,0,5),(4,3,1),(5,4,3),(3,5,5),(0,3,4),(1,4,-2),(2,5,-2)]
    inc=[[] for _ in range(6)]; balance=[0]*6
    for i,(u,v,w) in enumerate(edges):
        balance[u]-=w; balance[v]+=w; inc[u].append(i); inc[v].append(i)
    assert balance==[0]*6
    for ids in inc:
        a,b,c=sorted(abs(edges[i][2]) for i in ids)
        assert a+b==c and gcd(a,b)==1
        assert sum(edges[i][2]%2==0 for i in ids)==1
    def proper(colors): return all(len({colors[i] for i in ids})==3 for ids in inc)
    match={i for i,e in enumerate(edges) if e[2]%2==0}
    all_col=fixed=0
    for colors in product(range(3),repeat=9):
        if proper(colors):
            all_col+=1
            if all(colors[i]==0 for i in match): fixed+=1
    assert all_col>0 and fixed==0
    print('primitive ordered triples',triples,'prime chart checks',checks)
    print('prism proper colourings',all_col,'fixed parity matching extensions',fixed,'balance',balance)
if __name__=='__main__': main()
