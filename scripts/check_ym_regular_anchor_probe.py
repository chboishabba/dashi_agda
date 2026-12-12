#!/usr/bin/env python3
"""P38 exact finite incidence, probe and anchored spectral controls, not Wilson integration."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

checks=0
counts=defaultdict(int)
def check(ok, tag):
    global checks
    assert ok, tag
    checks+=1; counts[tag]+=1

def partition(L, planes):
    ps=sorted(planes); out={}; first=set(); intervals=[]
    for i,p in enumerate(ps):
        q=ps[i+1] if i+1<len(ps) else ps[0]+L
        I=tuple(t%L for t in range(p,q+1)); intervals.append(I)
        for t in I[1:-1]: out[t]=i
        if len(I)>2:first.add(I[1])
    return out,first,intervals

# Original four-dimensional Wilson incidence on irregular periodic cells.
for L,d in ((5,3),(6,4),(7,4),(8,5),(9,5)):
    planes=set(range(0,L,d)); labels,first,intervals=partition(L,planes)
    coords=list(product(range(L),repeat=4))
    def shift(x,i):return tuple((t+(j==i))%L for j,t in enumerate(x))
    def op(x):return all(t not in planes for t in x)
    def cell(x):return tuple(labels[t] for t in x)
    def active(e):return not op(e[0]) and op(shift(*e))
    def ends(e):return e[0],shift(*e)
    act_ps=[]; incidence=defaultdict(list)
    for x in coords:
        for i in range(4):
            for j in range(i+1,4):
                edges=((x,i),(shift(x,i),j),(shift(x,j),i),(x,j))
                ae=[e for e in edges if active(e)]
                if not ae:continue
                p=len(act_ps); act_ps.append((edges,ae))
                for e in edges:incidence[e].append(p)
    for p,(edges,ae) in enumerate(act_ps):
        i=ae[0][1]
        if any(e[1]!=i for e in ae):continue
        opens={x for e in edges for x in ends(e) if op(x)}
        if any(any(x[j] in first for j in range(4) if j!=i) for x in opens):continue
        if len(opens)==2 and len(ae)==2:
            probes=[e for e in edges if all(op(x) for x in ends(e))]
            typ='regular_difference'
        elif len(opens)==1 and len(ae)==1:
            probes=[e for e in edges if op(e[0]) and not op(shift(*e))]
            typ='regular_anchor'
        else:raise AssertionError((edges,ae,opens))
        check(len(probes)==1,typ)
        check(incidence[probes[0]]==[p],typ)
        check(len({cell(x) for x in opens})==1,typ)

# Nested endpoint separator factor support: every fine closed interval is
# contained in a coarse closed interval. The endpoint readout is nested.
for L in range(5,41):
    for d in range(2,L):
        P=set(range(0,L,d)); widths=[]
        while len(P)<L:
            _,_,coarse=partition(L,P)
            Q=P|{I[(len(I)-1)//2] for I in coarse if len(I)>2}
            _,_,fine=partition(L,Q)
            check(P<Q,'nested')
            for I in fine:check(any(set(I)<=set(J) for J in coarse),'nested')
            widths.append(max(len(I) for I in coarse)) # base support d_j+1
            P=Q
        check(sum(widths)<=4*d,'erosion')

# Exact covariant anchored line Poincare with sign transports. This is
# the scalar orthogonal-transport case of the vector triangle/CS proof.
for n in range(1,7):
    for v in product((-1,0,1),repeat=n):
        for signs in (tuple(1 for _ in range(n-1)),tuple(-1 for _ in range(n-1)),tuple((-1)**j for j in range(n-1))):
            D=sum((v[j]-signs[j]*v[j+1])**2 for j in range(n-1))+v[-1]**2
            check(sum(x*x for x in v)<=n*n*D,'anchor_poincare')

# Conditional probe argument's Hilbert CS and normalized spectral split.
# Orthogonal probe directions in a finite rational Euclidean score model.
for x in product((-2,-1,0,1,2),repeat=4):
    norm=sum(t*t for t in x)
    for j in range(1,5):
        d=sum(t*t for t in x[:j]); a=sum(t*t for t in x[:j])
        check(d*d<=norm*a,'probe_CS')
for lambdas in ((F(0),F(1,100),F(1,4),F(1)),(F(0),F(1,9),F(1,4),F(4,9))):
    for u in product((-1,0,1),repeat=4):
        for e in product((-1,0,1),repeat=4):
            for kappa in (F(1,20),F(1,4),F(1)):
                low=[i for i,l in enumerate(lambdas) if 0<l<=kappa]
                # b=A u + e; exact denominator-cleared squared triangle bound.
                lhs=sum((lambdas[i]*u[i]+e[i])**2/lambdas[i] for i in low)
                rhs=2*kappa*sum(t*t for t in u)+2*sum(e[i]**2/lambdas[i] for i in low)
                check(lhs<=rhs,'soft_split')
print('P38 exact finite controls:',checks,'PASS',dict(counts))
