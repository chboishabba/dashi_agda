#!/usr/bin/env python3
"""Exact finite reference for the original NonaryCompletion digit codecs.
A digit word, not a historical path; no semantic or guard promotion.
"""
from itertools import product


def geometry(d):
    assert 0 <= d <= 9
    return ('J',) if d == 9 else ('pair', d // 3 - 1, d % 3 - 1)


def from_geometry(g):
    if g == ('J',):
        return 9
    tag, a, b = g
    assert tag == 'pair' and a in (-1, 0, 1) and b in (-1, 0, 1)
    return 3 * (a + 1) + b + 1


def mode_phase(d):
    return min(d, 9 - d), int(d >= 5)


def from_mode_phase(m, p):
    assert 0 <= m <= 4 and p in (0, 1)
    return 9 - m if p else m


def address(word):
    n = 0
    for d in word:
        n = 10 * n + d
    return n


def slice_view(gs, start):
    coords = tuple((i, j, v) for i, g in enumerate(gs) if g[0] == 'pair'
                   for j, v in enumerate(g[1:]))
    tags = tuple(i for i, g in enumerate(gs) if g[0] == 'J')
    visible = coords[start:start+3]
    hidden = coords[:start] + coords[start+3:]
    return visible, (len(gs), tags, hidden)


def reopen(visible, residual):
    n, tags, hidden = residual
    by_id = {(i,j):v for i,j,v in visible + hidden}
    assert len(by_id) == len(visible) + len(hidden)
    assert set(by_id) == {(i,j) for i in range(n) if i not in tags for j in (0,1)}
    return tuple(('J',) if i in tags else ('pair', by_id[i,0], by_id[i,1]) for i in range(n))


def main():
    words=slices=0
    for length in range(4):
        for w in product(range(10),repeat=length):
            gs=tuple(map(geometry,w));mp=tuple(map(mode_phase,w))
            assert tuple(map(from_geometry,gs))==w
            assert tuple(from_mode_phase(*m) for m in mp)==w
            assert tuple(from_mode_phase(m,1-p) for m,p in mp)==tuple(9-d for d in w)
            size=sum(2 for d in w if d!=9)
            for start in range(max(1,size-2)):
                assert reopen(*slice_view(gs,start))==gs
                slices+=1
            words+=1
    for n in range(101):
        w=tuple(map(int,str(n)))
        assert address(w)==n and 10*(n//10)+n%10==n
    assert geometry(0)==('pair',-1,-1) and geometry(4)==('pair',0,0) and geometry(9)==('J',)
    assert address((0,2,4))==address((2,4))==24 and (0,2,4)!=(2,4)
    assert mode_phase(2)==(2,0) and mode_phase(4)==(4,0)
    assert tuple(from_mode_phase(m,1-p) for m,p in map(mode_phase,(2,4)))==(7,5)
    assert tuple(map(geometry,(2,4))) != tuple(map(geometry,(4,2)))
    print(f'PASS {words} words, {slices} indexed slice reopenings, 101 canonical ordinals; leading zeros, J and phase retained')


if __name__=='__main__':main()
