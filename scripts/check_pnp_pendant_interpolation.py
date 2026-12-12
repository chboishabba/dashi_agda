#!/usr/bin/env python3
"""Johl Brown / DASHI, agent-assisted. Reverse control on Zhou 2611.38525v1
and Vrana-Zuiddam 2611.34664v1 singleton-centered interpolation.
Classical Schoenberg negative-type test. Exact half-unit grid, not proof.
"""
import itertools, json


def campaign():
    rows=list(itertools.combinations_with_replacement(range(7),4))
    count=0; minq=10**9; maxr=0
    for a in rows:
        if a[-1]+a[-2]>8: continue
        for b in rows:
            if b[-1]+b[-2]>8 or a[-1]+b[-1]>6: continue
            r=a+b
            q=sum((1 if i//4==j//4 else -1)*((8 if i//4==j//4 else 6)-r[i]-r[j])**2
                  for i in range(8) for j in range(8) if i!=j)
            R=sum(x*x for x in r); T=sum(a)-sum(b)
            assert R<=80 and q==384+2*T*T-4*R and q>=64
            count+=1; minq=min(minq,q); maxr=max(maxr,R)
    return {'half_unit_orbits':count,'min_scaled_signed_sum':minq,'max_scaled_radial_sq':maxr}


if __name__=='__main__': print(json.dumps(campaign(),sort_keys=True))
