#!/usr/bin/env python3
"""Exact finite rational checks of two-copy active-factor cancellation.
Not a continuum Wilson, kernel, or weak-coupling acceptance test.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def swap(u,v,sites):
    return tuple(v[i] if i in sites else u[i] for i in range(len(u))), tuple(u[i] if i in sites else v[i] for i in range(len(u)))


def closure(s,active,scopes):
    c=set(s)
    while True:
        d=c.union(*(set(scopes[j]) for j in active if c.intersection(scopes[j])))
        if c==d:return c
        c=d


def run(seed):
    rng=Random(seed); n=4
    scopes=[(0,1),(1,2),(2,3),(1,)]
    states=list(product(range(2),repeat=n))
    left=[{x:Q(rng.randint(1,8),rng.randint(1,4)) for x in product(range(2),repeat=len(s))} for s in scopes]
    right=[dict(t) for t in left]
    right[3]={x:Q(rng.randint(1,8),rng.randint(1,4)) for x in right[3]}
    f=lambda u:Q(3*u[0]-1)
    g=lambda u:Q(2*u[3]+1)
    def W(u,tables):
        z=Q(1)
        for s,t in zip(scopes,tables):z*=t[tuple(u[i] for i in s)]
        return z
    checks=0
    for mode in ['B','A']:
        r=left if mode=='B' else right
        Z1=sum(W(u,left) for u in states); Z2=sum(W(u,r) for u in states)
        norm=Z1*Z2; total=Q(0); bad=Q(0); signed=Q(0); signed_good=Q(0)
        defect={j for j in range(len(scopes)) if left[j]!=r[j]}
        def factors(u,v):
            aa=[]; bb=[]
            for s,t,w in zip(scopes,left,r):
                def val(x,y):return t[tuple(x[i] for i in s)]*w[tuple(y[i] for i in s)]
                a=val(u,v)
                b=min(val(*swap(u,v,{i for i,bit in zip(s,mask) if bit})) for mask in product(range(2),repeat=len(s)))
                aa.append(a);bb.append(b)
            return aa,bb
        def weight(a,b,active):
            z=Q(1)
            for j in range(len(a)):z*=a[j]-b[j] if j in active else b[j]
            return z
        for u,v in product(states,repeat=2):
            aa,bb=factors(u,v);subtotal=Q(0)
            for mask in product(range(2),repeat=len(scopes)):
                active={j for j,b in enumerate(mask) if b}
                w=weight(aa,bb,active);subtotal+=w;total+=w
                c=closure({0},active,scopes)
                isbad=(3 in c) if mode=='B' else any(c.intersection(scopes[j]) for j in active&defect)
                mark=(f(u)-f(v))*(g(u)-g(v))/2 if mode=='B' else f(u)-f(v)
                signed+=w*mark
                if isbad:bad+=w
                else:
                    signed_good+=w*mark
                    u2,v2=swap(u,v,c)
                    assert weight(*factors(u2,v2),active)==w;checks+=1
                    mark2=(f(u2)-f(v2))*(g(u2)-g(v2))/2 if mode=='B' else f(u2)-f(v2)
                    assert mark2==-mark;checks+=1
            assert subtotal==W(u,left)*W(v,r);checks+=1
        assert total==norm and signed_good==0;checks+=2
        ef=sum(W(u,left)*f(u) for u in states)/Z1
        if mode=='B':
            eg=sum(W(u,left)*g(u) for u in states)/Z1
            direct=sum(W(u,left)*f(u)*g(u) for u in states)/Z1-ef*eg
            cap=Q(3*2,2)
        else:
            direct=ef-sum(W(u,r)*f(u) for u in states)/Z2
            cap=Q(3)
        assert signed/norm==direct;checks+=1
        assert abs(direct)<=cap*bad/norm;checks+=1
    return checks


if __name__=='__main__':
    count=sum(run(seed) for seed in range(8))
    print(f'PASS: 8 positive coupled factor graphs, both A/B, {count} exact rational assertions')
