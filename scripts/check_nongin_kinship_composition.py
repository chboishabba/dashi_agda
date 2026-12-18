#!/usr/bin/env python3
"""Finite structural fixtures, not empirical family observations or Agda execution."""
from itertools import product, combinations
from collections import deque

def reachable(v, edges, start):
    adj={x:set() for x in v}
    for a,b in edges: adj[a].add(b); adj[b].add(a)
    seen={start}; q=deque([start])
    while q:
        for x in adj[q.popleft()]-seen: seen.add(x); q.append(x)
    return seen

def components(v,edges):
    rest=set(v); count=0
    while rest: rest-=reachable(v,edges,next(iter(rest))); count+=1
    return count

# Shared supports are stable identity tokens, not names or inferred equivalences.
for n in range(1,17):
    charts=[('P','Q',i) for i in range(n)]
    people=set().union(*(set(c) for c in charts))
    assert len(people)==n+2
    assert sum(map(len,charts))==3*n
    assert all(c==('P','Q',i) for i,c in enumerate(charts))

# Two three-generation groups, each with two siblings.
local=('gA','gB','pA','pB','sA','sB')
links=(('gA','pA'),('gB','pA'),('pA','sA'),('pB','sA'),('pA','sB'),('pB','sB'))
v=set(product(range(2),local))
old={((i,a),(i,b)) for i in range(2) for a,b in links}
assert components(v,old)==2
for a,b in product(local,repeat=2):
    assert (1,b) not in reachable(v,old,(0,a))
# Each choice of partners between the two sibling groups is tested.
for l,r in product(('sA','sB'),repeat=2):
    seam=((0,l),(1,r)); new=old|{seam}
    assert old<=new and components(v,new)==1
    assert len(v)==12 and len(new)==13
    assert len(new)-len(v)+1==len(old)-len(v)+2==2
    for a,b in product(local,repeat=2):assert (1,b) in reachable(v,new,(0,a))
    # Explicit admission of a distinct dependent and its two support relations.
    child=(2,'dependent'); ext=v|{child}; ext_edges=new|{(seam[0],child),(seam[1],child)}
    assert len(ext)==13 and len(ext_edges)==15 and components(ext,ext_edges)==1
    assert len(ext_edges)-len(ext)+1==3
    assert {edge for edge in ext_edges if child not in edge}==new
    # Household labels are independent views; moving a sibling changes neither graph.
    homes={x:x[0] for x in v}; moved={**homes,seam[0]:2,seam[1]:2}
    assert moved!=homes and components(v,new)==1
# split pushout: all maps to binary outcomes agree on common labels iff
# a merged map exists, unique on every person, including empty overlaps.
checks=0
for s,l,r in product(range(3),repeat=3):
    for f in product(range(2),repeat=s+l):
        for g in product(range(2),repeat=s+r):
            if f[:s]==g[:s]:
                h=f+g[s:]
                assert h[:s+l]==f and h[:s]+h[s+l:]==g
                assert sum(z[:s+l]==f and z[:s]+z[s+l:]==g for z in product(range(2),repeat=s+l+r))==1
            else:
                assert not any(z[:s+l]==f and z[:s]+z[s+l:]==g for z in product(range(2),repeat=s+l+r))
            checks+=1
print(f'PASS: 16 sibling sizes, 4 couple seams, 144 cross-pair paths, 4 explicit dependent extensions, {checks} split-gluing map pairs')
# Two distinct couples between the same sibling groups, both bijections.
for order in [('sA','sB'),('sB','sA')]:
    seam1=((0,'sA'),(1,order[0])); seam2=((0,'sB'),(1,order[1]))
    one=old|{seam1}; two=one|{seam2}
    assert components(v,one)==components(v,two)==1
    assert seam2 not in one and seam2[1] in reachable(v,one,seam2[0])
    assert len(two)-len(v)+1==len(one)-len(v)+2==3
# Pointwise role reopening over all pairs of charts on a 4-person carrier.
charts=list(product(range(4),repeat=3)); matched=0
for x,y in product(charts,repeat=2):
    if x[:2]!=y[:2]:continue
    family=x[:2]+(x[2],y[2]); assert family[:3]==x and family[:2]+family[3:]==y
    matched+=1
assert matched==256
print('PASS: 2 double-couple matchings, 256 matched chart pairs (4096 considered)')
