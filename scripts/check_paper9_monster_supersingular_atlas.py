#!/usr/bin/env python3
"""Finite arithmetic donor; classical Deuring/Legendre criterion, not a kernel proof."""
from math import comb
import json

OGG = (2,3,5,7,11,13,17,19,23,29,31,41,47,59,71)
CONTROLS = (37,43,53,61,67,73)
K = -640320**3


def supersingular(p):
    if p == 2:  # classical unique coarse j; not a Legendre chart
        return {(0,0)}
    d = next(x for x in range(1,p) if pow(x,(p-1)//2,p) == p-1)
    def add(x,y): return ((x[0]+y[0])%p,(x[1]+y[1])%p)
    def mul(x,y): return ((x[0]*y[0]+d*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
    def power(x,n):
        y = (1,0)
        while n:
            if n&1: y = mul(y,x)
            x = mul(x,x)
            n //= 2
        return y
    m = (p-1)//2
    coeff = [comb(m,i)**2%p for i in range(m+1)]
    values = set()
    for a in range(p):
        for b in range(p):
            l = (a,b)
            if l in ((0,0),(1,0)): continue
            h = (0,0)
            for c in reversed(coeff): h = add(mul(h,l),(c,0))
            if h != (0,0): continue
            num = mul((256%p,0),power(add(add(power(l,2),((-a)%p,(-b)%p)),(1,0)),3))
            den = mul(power(l,2),power(((1-a)%p,(-b)%p),2))
            values.add(mul(num,power(den,p*p-2)))
    return values


def phi2(x,y,p):
    return (x**3+y**3-x*x*y*y+1488*x*y*(x+y)-162000*(x*x+y*y)+40773375*x*y+8748000000*(x+y)-157464000000000)%p


def main():
    rows = []
    for p in sorted(OGG+CONTROLS):
        ss = supersingular(p)
        rational = sorted(a for a,b in ss if b==0)
        pairs = len(ss)-len(rational)
        assert pairs%2 == 0
        assert (pairs==0) == (p in OGG)
        if p >= 5:
            expected = p//12 + {1:0,5:1,7:1,11:2}[p%12]
            assert len(ss)==expected
        j = K%p
        inert = (p==2) or pow(-163%p,(p-1)//2,p)==p-1
        assert (j in rational)==inert
        edges = [] if p==2 else [(x,y) for x in rational for y in rational if phi2(x,y,p)==0]
        assert all((y,x) in edges for x,y in edges)
        rows.append(dict(p=p,ss_count=len(ss),rational_j=rational,frobenius_pairs=pairs//2,
                         cm163_j=j,cm163_inert=inert,phi2_support=edges))
    monster = [r for r in rows if r['p'] in OGG]
    assert sum(r['ss_count'] for r in monster)==42
    assert sum(r['ss_count']-1 for r in monster)==27
    assert max(r['ss_count']-1 for r in monster)==6
    print(json.dumps(rows,indent=2))
    print('PASS: 15 strata, 42 coordinates, 27 cycle ranks; 6 negative-control primes')
    print('CM163 supersingular anchors:',[(r['p'],r['cm163_j']) for r in monster if r['cm163_inert']])
    print('CM163 ordinary controls:',[(r['p'],r['cm163_j']) for r in monster if not r['cm163_inert']])
    print('Phi2 directed support pairs:',sum(len(r['phi2_support']) for r in monster))


if __name__ == '__main__': main()
