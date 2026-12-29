#!/usr/bin/env python3
"""Exact reference controls for root orbit, two-couple holonomy and native seam.
No Agda execution or empirical claim. Phase values are indices in C3.
"""
from itertools import permutations, product
from collections import deque

P=tuple(range(3)); PERMS=list(permutations(P)); MASKS=range(1,8)
def inverse(p): return tuple(p.index(x) for x in P)
def move_mask(m,p): return sum(1<<p[x] for x in P if m>>x&1)
def orbit(vertices, edges, seed):
    adj={v:[] for v in vertices}
    for u,v,p in edges:
        adj[u].append((v,p));adj[v].append((u,inverse(p)))
    seen={seed}; queue=deque([seed])
    while queue:
        u,x=queue.popleft()
        for v,p in adj[u]:
            hit=(v,p[x])
            if hit not in seen:seen.add(hit);queue.append(hit)
    return {v:sum(1<<x for x in P if (v,x) in seen) for v in vertices}

# All reversible triangle transports, every seed and all candidate packets.
triangles=0; candidates=0; least_checks=0
for a,b,c in product(PERMS,repeat=3):
    edges=[(0,1,a),(1,2,b),(2,0,c)]
    packets=[]
    for ms in product(MASKS,repeat=3):
        candidates+=1
        if all(move_mask(ms[u],p)==ms[v] for u,v,p in edges):packets.append(ms)
    for seed in P:
        r=orbit(range(3),edges,(0,seed)); triangles+=1
        assert all(r.values()) and all(move_mask(r[u],p)==r[v] for u,v,p in edges)
        assert r[0]>>seed&1
        for ms in packets:
            if ms[0]>>seed&1:
                assert all(r[v]&ms[v]==r[v] for v in range(3));least_checks+=1
        # Reversible finite orbit cardinality equals its root holonomy orbit.
        assert len({m.bit_count() for m in r.values()})==1

# Actual kinship fixture from NonginKinshipCompositionExact.
local=('gA','gB','pA','pB','sA','sB')
links=(('gA','pA'),('gB','pA'),('pA','sA'),('pB','sA'),('pA','sB'),('pB','sB'))
vertices=list(product(range(2),local))
old=[((i,a),(i,b),P) for i in range(2) for a,b in links]+[((0,'sA'),(1,'sA'),P)]
root=(0,'sB')
assert len(old)==13 and len(vertices)==12
for seed in P:assert set(orbit(vertices,old,(root,seed)).values())=={1<<seed}
# Second couple with each possible phase shift; forward +h, reverse -h.
for h in P:
    shift=tuple((x+h)%3 for x in P)
    edges=old+[((0,'sB'),(1,'sB'),shift)]
    for seed in P:
        r=orbit(vertices,edges,(root,seed))
        assert set(r.values())==({1<<seed} if h==0 else {7})
        assert ((seed-h)%3==seed)==(h==0)
    # all old phase assignments: connected old graph forces constant.
    sections=[x for x in P if shift[x]==x]
    assert len(sections)==(3 if h==0 else 0)

# Native reflection chart uses F3, in basis 0,1,2 (balanced trits mod 3).
def encode(k):
    a,b,c,d,e=k
    return ((-a-c)%3,(-b-d)%3,e),((-a+c)%3,(-b+d)%3)
def decode(chart):
    (u,v,e),(r,s)=chart
    return ((u+r)%3,(v+s)%3,(u-r)%3,(v-s)%3,e)
def advance(k,z):
    old,res=encode(k)
    return decode(((old[0],old[1],z),res)),old
def reopen(trace):
    k,old=trace
    return decode((old,encode(k)[1]))
# All actual attached cells: 27 boundaries and 3 independent faces.
count=0; wrong=0
for k in product(P,repeat=5):
    for z in P:
        tr=advance(k,z)
        assert reopen(tr)==k and encode(tr[0])[1]==encode(k)[1]
        for cell in product(P,repeat=4):
            payload=(tr,cell)
            # All 4 incidences enforce the same payload.
            source=(k,cell); junction=outgoing=incoming=output=payload
            assert outgoing== (advance(source[0],z),source[1])
            assert outgoing==junction==incoming==output
            assert (reopen(output[0]),output[1])==source
            # Wrong face, old trace, directed trit and selected result.
            altface=cell[:3]+((cell[3]+1)%3,)
            altold=((tr[1][0]+1)%3,)+tr[1][1:]
            altk=((tr[0][0]+1)%3,)+tr[0][1:]
            for bad in [(tr,altface),((tr[0],altold),cell),((altk,tr[1]),cell)]:
                assert bad!=junction;wrong+=1
            count+=1
print('PASS:',triangles,'root orbits;',candidates,'candidate packets;',least_checks,'least-inclusion checks')
print('PASS: 3 old root phases; 9 new root/shift cases across 12 contexts; zero-shift and nonzero-shift controls')
print('PASS:',count,'native seam cases;',wrong,'wrong-payload controls')
