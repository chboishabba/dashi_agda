#!/usr/bin/env python3
"""Synthetic arithmetic only: no cryptographic protocol or private data."""
from itertools import product
from random import Random

P = 17

def mle(values, point):
    values = list(values)
    for x in point:
        h = len(values) // 2
        values = [((1-x)*a+x*b) % P for a,b in zip(values[:h],values[h:])]
    assert len(values) == 1
    return values[0]

def eq(x, y):
    out = 1
    for a,b in zip(x,y):
        out = out*((1-a)*(1-b)+a*b) % P
    return out

def main():
    rng = Random(1571)
    selectors = weighted = rounds = degree = 0
    for n in range(1,5):
        cube = list(product((0,1), repeat=n))
        for _ in range(16):
            a,b,c = ([rng.randrange(P) for _ in cube] for _ in range(3))
            r = [(x*y-z)%P for x,y,z in zip(a,b,c)]
            for i,u in enumerate(cube):
                assert tuple((v+1)//2 for v in (2*t-1 for t in u)) == u
                assert mle(r,u)==r[i]==(mle(a,u)*mle(b,u)-mle(c,u))%P
                selectors += 1
            tau = tuple(rng.randrange(P) for _ in range(n))
            def g(x):
                return eq(tau,x)*(mle(a,x)*mle(b,x)-mle(c,x))%P
            claim = sum(g(u) for u in cube)%P
            assert claim == mle(r,tau)
            weighted += 1
            prefix=()
            for k in range(n):
                suffix=list(product((0,1),repeat=n-k-1))
                vals=[sum(g(prefix+(t,)+u) for u in suffix)%P for t in range(P)]
                assert claim==(vals[0]+vals[1])%P
                t=rng.randrange(P)
                claim=vals[t]; prefix+=(t,)
                rounds+=1
                delta=vals
                for _ in range(4):
                    delta=[(y-x)%P for x,y in zip(delta,delta[1:])]
                assert all(x==0 for x in delta)
                degree+=1
            assert claim==g(prefix)
    assert mle([0,1],(2,)) != mle([0,1],(2,))**2 % P
    assert sum([1,16])%P == 0
    roots=0
    for coeff in product(range(P),repeat=4):
        if not any(coeff): continue
        d=max(i for i,v in enumerate(coeff) if v)
        zeros=sum(sum(v*t**i for i,v in enumerate(coeff))%P==0 for t in range(P))
        assert zeros<=d
        roots+=1
    print(f'selector={selectors} weighted_zero_check={weighted} honest_rounds={rounds} cubic_degree_checks={degree} nonzero_degree_le3_root_cases={roots}')
    print('negative controls=2 PASS')

if __name__=='__main__':
    main()
