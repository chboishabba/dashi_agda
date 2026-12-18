#!/usr/bin/env python3
"""Exact product source for the existing public cylinder field, not a fitted tensor."""
from itertools import product
import numpy as np
import check_hyperfabric_27_729_19683_refinement as G
import check_cut65_factor_terminal as F
import check_cut64_terminal_path as T


def factors(k,d):
    assert 3<=k<d
    r=d-k; mid=d//2
    base=list(G.sites(k))
    ones=[1,1,1]; sq=[1,0,1]
    u=[2*p[0]-3*p[1]+p[2]**2+1-(p[mid]**2 if mid<k else 0) for p in base]
    terms=[(u,[ones]*r),([4+p[0] for p in base],[ones]*(r-1)+[[-1,0,1]])]
    if mid>=k:
        tail=[ones]*r; tail[mid-k]=sq
        terms.append(([-1]*len(base),tail))
    return terms


def main():
    checks=0
    for d in (6,9):
        k=3; terms=factors(k,d)
        a=F.dense(terms,k,d-k)
        assert list(a.flat)==[G.field(p) for p in G.sites(d)]
        checks+=3**d
        for t in (0,3,32):
            got,D,m,bits=F.compact([terms,[]],k,d-k,t)
            want,dc=T.direct(a,np.zeros_like(a),k,t)
            assert all(x==D*y for x,y in zip(got,want))
            checks+=3**k
            print(f'{3**d}->27 t={t}: terms={len(terms)} compact mul={m.mul} direct mul={dc} output bits={bits}')
    # Same original formula at larger depth; no dense field created.
    d=63; k=3; terms=factors(k,d)
    got,D,m,bits=F.compact([terms,[]],k,d-k,32)
    assert all(x>=0 for x in got) and sum(got)>0
    print(f'compact-only d={d}: {len(terms)} terms, {sum(len(u)+3*len(v) for u,v in terms)} source entries, {m.mul} counted multiplies, output bits={bits}; no dense comparison')
    print(f'PASS {checks} exact source and marginal comparisons')


if __name__=='__main__':
    main()
