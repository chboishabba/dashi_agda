"""Independent exhaustive F3/global-cover oracle; no producer imports."""
from itertools import product
from random import Random
import json


def plus(a, b):
    return tuple((x+y) % 3 for x,y in zip(a,b))


def scale(c, a):
    return tuple(c*x % 3 for x in a)


def evaluate(cols, coeff, r):
    s=(0,)*r
    for a,c in zip(cols,coeff):
        s=plus(s,scale(c,a))
    return s


def span(cols,r):
    s={(0,)*r}
    for a in cols:
        s={plus(x,scale(c,a)) for x in s for c in range(3)}
    return s


def run():
    rng=Random(1432026)
    stats=dict(sources=0,cuts=0,inhabited_cuts=0,pivot_checks=0,counts=0,empty=0)
    for _ in range(120):
        n=rng.randrange(2,7);r=rng.randrange(2,6)
        cols=[rng.choice([a for a in product(range(2),repeat=r) if any(a)]) for _ in range(n)]
        target=(1,)*r
        allx=list(product(range(3),repeat=n))
        kernel=[x for x in allx if evaluate(cols,x,r)==(0,)*r]
        sol=[x for x in allx if evaluate(cols,x,r)==target]
        boundary={}
        for mask in range(1<<n):
            I=[i for i in range(n) if mask>>i&1];Q=[i for i in range(n) if not mask>>i&1]
            left=[cols[i] for i in I];right=[cols[i] for i in Q]
            U,W=span(left,r),span(right,r)
            directions={evaluate(left,[x[i] for i in I],r) for x in kernel}
            assert directions==U&W
            direct={u for u in U if tuple((a-b)%3 for a,b in zip(target,u)) in W}
            assert direct=={evaluate(left,[x[i] for i in I],r) for x in sol}
            if sol:
                origin=evaluate(left,[sol[0][i] for i in I],r)
                assert direct=={plus(origin,d) for d in directions}
                stats['inhabited_cuts']+=1
            # Select an information set by increasing distinct projected
            # tuples, not by the producer's packed elimination algorithm.
            d=0;k=len(directions)
            while k>1:
                assert k%3==0;k//=3;d+=1
            piv=[];classes=1
            for j in range(r):
                new=len({tuple(x[i] for i in piv+[j]) for x in directions})
                if new>classes:
                    assert new==3*classes;piv.append(j);classes=new
            assert len(piv)==d and classes==len(directions)
            B={s for s in direct if all(x<2 for x in s)}
            assert len(B)<=2**d
            assert len({tuple(s[i] for i in piv) for s in B})==len(B)
            boundary[mask]=B;stats['cuts']+=1;stats['pivot_checks']+=1
        order=list(range(n));rng.shuffle(order)
        def fold(ids):
            mask=sum(1<<i for i in ids);allowed=boundary[mask]
            if len(ids)==1:
                return {s:1 for s in [(0,)*r,cols[ids[0]]] if s in allowed}
            mid=len(ids)//2;L,Q=fold(ids[:mid]),fold(ids[mid:]);T={}
            for u,a in L.items():
                for v,b in Q.items():
                    w=tuple(x+y for x,y in zip(u,v))
                    if w in allowed:T[w]=T.get(w,0)+a*b
            return T
        count=sum(all(sum(a[j]*c for a,c in zip(cols,x))==1 for j in range(r)) for x in product(range(2),repeat=n))
        assert fold(order).get(target,0)==count
        stats['sources']+=1;stats['counts']+=1;stats['empty']+=int(count==0)
    return stats


if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True))
