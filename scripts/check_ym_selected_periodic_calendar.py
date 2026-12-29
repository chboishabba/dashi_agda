"""Finite exact checks of periodic reflection copying and calendar exponents."""
from itertools import product, combinations
from random import Random
from collections import Counter


def reflect_copy(a, s):
    L = len(a); H = {(s+i)%L for i in range(L//2)}
    r = lambda i: (2*s-1-i)%L
    return tuple(a[i] if i in H else a[r(i)] for i in range(L)), tuple(a[r(i)] if i in H else a[i] for i in range(L))


def agreements(a):
    return sum(a[i]==a[(i+1)%len(a)] for i in range(len(a)))


def run():
    n=0
    for L in (4,6,8,10):
        for a in product(range(2),repeat=L):
            for s in range(L):
                b,c=reflect_copy(a,s)
                bad=sum(a[(i-1)%L]!=a[i] for i in (s,(s+L//2)%L))
                assert agreements(b)+agreements(c)==2*agreements(a)+2*bad; n+=1
    # Four-dimensional face dissemination on non-dyadic even periods.
    for L in (4,6,10,12):
        for i,j in combinations(range(4),2):
            transverse=[k for k in range(4) if k not in (i,j)]
            for bits in product(range(2),repeat=2):
                hits=Counter()
                for x in product(range(L),repeat=4):
                    y=list(x)
                    for k,b in zip(transverse,bits): y[k]=(x[k]+((b-x[k])%2))%L
                    hits[tuple(y)]+=1
                assert len(hits)==L**4//4 and set(hits.values())=={4}; n+=1
                assert all(all(x[k]%2==b for k,b in zip(transverse,bits)) for x in hits); n+=1
    # Exact log-cost envelopes in a common base: columns=3^c,
    # block=3^b, c*J^2<=b. Weighted tail estimate after J>=K.
    rng=Random(20261206)
    for _ in range(500):
        J=sorted(rng.randrange(4,25) for _ in range(20))
        c=[rng.randrange(1,8) for _ in J]
        b=[x*j*j+rng.randrange(7) for x,j in zip(c,J)]
        K=rng.randrange(4,25)
        tail=[i for i,j in enumerate(J) if j>=K]
        assert K*K*sum(c[i] for i in tail)<=sum(b[i] for i in tail); n+=1
        assert K*K*sum(c)<=K*K*sum(c[i] for i in range(len(J)) if J[i]<K)+sum(b); n+=1
    print(f'{n} exact assertions PASS')


if __name__=='__main__': run()
