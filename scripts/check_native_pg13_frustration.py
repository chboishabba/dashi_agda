"""Native P3^3 puncture / PG13 orientation graph, not PG incidence or physical energy.
Original owners: HyperfabricPunctured27Projective13OrientationExact,
Base369Ternary27HypervoxelFabricGeometryExact. Classical signed graph frustration.
"""
from itertools import product, combinations
from collections import Counter
from fractions import Fraction
import json
import argparse
from pathlib import Path

def run():
    X=[x for x in product((-1,0,1),repeat=3) if any(x)]
    def neg(x): return tuple(-v for v in x)
    def rep(x): return x if next(v for v in x if v)>0 else neg(x)
    A=sorted(set(map(rep,X))); E={}; lifts=Counter()
    for x,y in combinations(X,2):
        if sum(abs(a-b) for a,b in zip(x,y))!=1: continue
        u,v=rep(x),rep(y); b=int((x!=u)^(y!=v)); k=tuple(sorted((A.index(u),A.index(v))))
        assert k not in E or E[k]==b
        E[k]=b; lifts[k]+=1
    assert len(A)==13 and len(E)==24 and set(lifts.values())=={2}
    def score(s): return sum((s[i]^s[j])!=b for (i,j),b in E.items())
    hist=Counter(score(s) for s in product((0,1),repeat=13))
    assert min(hist)==5 and hist[5]==48 and sum(hist.values())==8192
    support=lambda i:sum(v!=0 for v in A[i]); axes=[i for i in range(13) if support(i)==1]; faces=[i for i in range(13) if support(i)==2]; corners=[i for i in range(13) if support(i)==3]
    assert all((i in faces)!=(j in faces) for i,j in E)
    # Coordinate reflections normalize the three axial signs independently.
    for g in product((-1,1),repeat=3):
        v=[tuple(a*b for a,b in zip(g,x)) for x in A]; p=[A.index(rep(x)) for x in v]; h=[int(x!=rep(x)) for x in v]
        assert len(set(p))==13
        for (i,j),b in E.items(): assert E[tuple(sorted((p[i],p[j])))]==b^h[i]^h[j]
    rows=[]
    for bits in product((0,1),repeat=4):
        s=dict(zip(corners,bits))|dict.fromkeys(axes,0); costs=[]; mult=1
        for f in faces:
            req=[s[j if i==f else i]^b for (i,j),b in E.items() if f in (i,j)]
            assert len(req)==4
            n=sum(req); costs.append(min(n,4-n)); mult*=2 if n==2 else 1
        rows.append((list(bits),sum(costs),mult))
    assert min(r[1] for r in rows)==5 and 8*sum(r[2] for r in rows if r[1]==5)==48
    # Independent equilibrium example: all 13 assignments are not required to satisfy all edges.
    # At weight 2^-score use single-bit Metropolis, exact detailed balance on every edge.
    Z=sum(Fraction(n,2**e) for e,n in hist.items()); checks=0
    for s in product((0,1),repeat=13):
        w=Fraction(1,2**score(s))
        for k in range(13):
            t=s[:k]+(1-s[k],)+s[k+1:]; v=Fraction(1,2**score(t))
            assert w*min(1,v/w)/13==v*min(1,w/v)/13
            checks+=1
    return dict(status='PASS',vertices=13,edges=24,signed_edges=48,assignments=8192,minimum=5,minimizers=48,histogram=dict(sorted(hist.items())),axis_normalized_rows=rows,partition_at_half=str(Z),detailed_balance_checks=checks,scope='Exact finite graph diagnostic; not physical rates or kernel proof')
if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('--receipt',type=Path); a=p.parse_args(); result=json.dumps(run(),indent=2)+'\n'; print(result)
    if a.receipt: a.receipt.write_text(result)
