"""Finite reference: signed-corner F3 ranks and affine-code mixture barriers.
Not the native 369 optimizer, a tape lower bound, or a gate-count comparison.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import permutations, product
from math import comb
import json


def esop_dist(n):
    N = 1 << n
    masks = [sum(1 << x for x in range(N) if all(t == 0 or t == 2*((x >> j)&1)-1 for j,t in enumerate(ts))) for ts in product((-1,0,1), repeat=n)]
    dist = [-1]*(1 << N); dist[0] = 0; q = deque([0])
    while q:
        f = q.popleft()
        for m in masks:
            g = f ^ m
            if dist[g] < 0:
                dist[g] = dist[f]+1; q.append(g)
    return dist


@lru_cache(None)
def rank3(bits, a, b):
    M = [[1 if (bits >> (i*b+j)) & 1 else 2 for j in range(b)] for i in range(a)]
    r = 0
    for j in range(b):
        p = next((i for i in range(r,a) if M[i][j]), None)
        if p is None: continue
        M[r],M[p] = M[p],M[r]
        M[r] = [(v*M[r][j])%3 for v in M[r]]
        for i in range(r+1,a):
            c = M[i][j]
            if c: M[i] = [(u-c*v)%3 for u,v in zip(M[i],M[r])]
        r += 1
        if r == a: break
    return r


def ranks(n):
    N = 1 << n; full = N-1; dist = esop_dist(n)
    # Index signed corners only; zero-extension to actual neutral coordinates
    # preserves cut rank by adding zero rows/columns, not wildcard sums.
    maps = {}
    for S in range(1,full):
        if S > (full ^ S): continue
        left = [x for x in range(N) if x & S == x]
        right = [x for x in range(N) if x & (full ^ S) == x]
        maps[S] = (len(left),len(right),[x|y for x in left for y in right])
    orders = []
    for p in permutations(range(n)):
        cuts = []; S = 0
        for j in p[:-1]:
            S |= 1 << j; cuts.append(min(S,full^S))
        if tuple(cuts) not in orders: orders.append(tuple(cuts))
    hist = Counter(); example = None
    for f,d in enumerate(dist):
        rr = {S:rank3(sum(((f>>x)&1)<<j for j,x in enumerate(ix)),a,b) for S,(a,b,ix) in maps.items()}
        best = min(sum(2*u*v for u,v in zip((1,)+tuple(rr[S] for S in cuts),tuple(rr[S] for S in cuts)+(1,))) for cuts in orders)
        hist[d,best] += 1
        if f == ((1<<N)-1) ^ (1<<4): example = dict(esop=d, tt_entries=best)
    assert sum(hist.values()) == 1<<N
    return dict(n=n, functions=1<<N, esop_sum=sum(dist), tt_entry_sum=sum(c*v for (d,c),v in hist.items()), joint_hist={f'{d},{c}':v for (d,c),v in sorted(hist.items())}, all_except_100=example if n==3 else None)


def parity_controls():
    checks = 0
    for n in range(2,9):
        N = 1<<n
        for r in range(n):
            L = 1<<(r+1); m = N//L
            # Every degree <=r monomial has even parity on every block.
            for S in range(N):
                if S.bit_count()>r: continue
                for start in range(0,N,L):
                    assert sum((x&S)==S for x in range(start,start+L))%2 == 0
                    checks += 1
            # Sparse repair can toggle at most one block parity per flip.
            for h in range(min(3,m)+1):
                assert sum(comb(m,j) for j in range(h+1)) <= 2**m
                for flips in range(min(1<<N,256)):
                    if flips.bit_count() > h: continue
                    assert sum(((flips>>start)&((1<<L)-1)).bit_count()%2 for start in range(0,N,L)) <= h
                    checks += 1
    # Exact affine mixture on F2^2: same linear code, opposite coset.
    C = (0,3)
    bias = lambda xs,a: sum((-1)**((x&a).bit_count()%2) for x in xs)
    assert bias(C,3)==2 and bias(tuple(x^1 for x in C),3)==-2
    assert bias(C+tuple(x^1 for x in C),3)==0
    return dict(checks=checks, affine_coset_cancellation=True)


if __name__ == '__main__':
    print(json.dumps(dict(rank_reference=[ranks(n) for n in (3,4)], parity=parity_controls()),sort_keys=True))
