#!/usr/bin/env python3
"""Exact scalar incidence tests for the native flat-fibre pressure brackets.
Tests the actual constrained Wilson quadratic stencil, not analytic limits.
"""
from itertools import product
from collections import Counter
from random import Random
from fractions import Fraction as Q
from check_ym_native_bloch_quantum_certificate_20261202 import RF as ROWS

def run(M,R):
    roots=list(product(range(M),repeat=4))
    def block(root):return tuple(x//R for x in root)
    rows=[]; inside=[]; outside=[]; touch=Counter()
    for root in roots:
        for row in ROWS:
            r=Counter()
            for (a,d),v in row.items():
                rr=tuple((x+y)%M for x,y in zip(root,d));r[rr,a]+=v
            r={k:v for k,v in r.items() if v}; rows.append(r)
            if len({block(k[0]) for k in r})<=1:inside.append(r)
            else:outside.append(r);touch.update(r.keys())
    assert max(touch.values(),default=0)<=6
    rng=Random(M*100+R); checks=1
    for _ in range(12):
        h={(r,a):rng.randrange(-3,4) for r in roots for a in range(45)}
        norm=sum(v*v for v in h.values())
        def e(rs):return sum(sum(h[k]*v for k,v in row.items())**2 for row in rs)
        full=e(rows);inter=e(inside);boundary=e(outside)
        assert full==inter+boundary; checks+=1
        assert norm<=48*full<=48*24*norm; checks+=1
        assert boundary<=4*sum(c*h[k]**2 for k,c in touch.items());checks+=1
        assert boundary<=24*sum(h[k]**2 for k in touch);checks+=1
        assert Q(3,4)*inter+Q(1,192)*norm<=full<=inter+24*sum(h[k]**2 for k in touch);checks+=1
    print(M,R,'cells',len(roots),'cross rows',len(outside),'affected free slots',len(touch),'checks',checks)
    return checks

if __name__=='__main__':
    n=sum(run(M,R) for M,R in [(2,1),(3,1),(3,2),(4,2),(5,3)])
    assert n==305
    print('PASS',n,'exact incidence assertions')
