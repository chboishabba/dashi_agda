"""Exact finite coefficients of SU(2) graph Haar integrals, not a gap test."""
from fractions import Fraction as Q
from itertools import product, combinations
from collections import Counter, defaultdict
from math import prod
from random import Random

checks=0
def ck(v):
    global checks
    assert v
    checks+=1

I=(1,0,0,0)
units=[tuple(int(i==j)*s for i in range(4)) for j in range(4) for s in (1,-1)]
def mul(a,b):
    w,x,y,z=a; v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)
def inv(a): return (a[0],-a[1],-a[2],-a[3])
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sc(t,a): return tuple(t*x for x in a)
def moment(xs):
    c=Counter(xs)
    if any(n%2 for n in c.values()): return Q(0)
    return Q(prod(prod(range(1,n,2)) for n in c.values()),prod(range(4,4+len(xs),2)))
def pairings(xs):
    if not xs: yield {}; return
    a,*rest=xs
    for i,b in enumerate(rest):
        for p in pairings(rest[:i]+rest[i+1:]): yield {**p,a:b,b:a}

def wire_terms(edges):
    inc=defaultdict(list)
    for k,(u,v) in enumerate(edges): inc[u].append(2*k); inc[v].append(2*k+1)
    if any(len(xs)%2 for xs in inc.values()): return
    denom=prod(prod(range(4,4+len(xs),2)) for xs in inc.values())
    for ps in product(*(pairings(xs) for xs in inc.values())):
        p={k:v for a in ps for k,v in a.items()}; seen=set(); loops=[]
        for a in range(2*len(edges)):
            if a in seen: continue
            x=a; walk=[]
            while x not in seen:
                y=x^1; seen.update((x,y)); walk.append((x//2,1 if x%2==0 else -1)); x=p[y]
            ck(x==a); loops.append(walk)
        yield Q(4**len(loops),denom),loops

def hol(walk,vs):
    a=I
    for k,s in walk: a=mul(a,vs[k] if s==1 else inv(vs[k]))
    return a

def exact_wire(terms,vs): return sum(w*prod(hol(l,vs)[0] for l in loops) for w,loops in terms)
def exact_direct(edges,vs):
    # q_v dot (q_u V_e); basis-coordinate expansion, independent of pairing code.
    mat=[]
    for v in vs:
        mat.append([mul(units[2*i],v) for i in range(4)])
    ans=Q(0)
    for ii in product(range(4),repeat=len(edges)):
        inc=defaultdict(list); sign=1
        for k,(u,v) in enumerate(edges):
            col=mat[k][ii[k]]; j=next(j for j,x in enumerate(col) if x)
            sign*=col[j];inc[u].append(ii[k]);inc[v].append(j)
        ans+=sign*prod(moment(xs) for xs in inc.values())
    return ans

def jetmul(a,b):
    return [tuple(sum(mul(a[j],b[k-j])[i] for j in range(k+1)) for i in range(4)) for k in range(3)]
def holjet(walk,vs):
    a=[I,(0,0,0,0),(0,0,0,0)]
    for k,s in walk:
        v=vs[k]; n=sum(x*x for x in v)
        a=jetmul(a,[I,sc(s,v),sc(Q(-n,2),I)])
    return a

rng=Random(98408)
# Actual graph edges: six parallel singleton staples, root-star K_(2,2,2,2).
star=[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2]
ck(len(star)==24)
# All graph triangles and sampled closed walks, including parallel edges and repeats.
fixtures=[[(0,1)]*2,[(0,1)]*4,[(0,1)]*6,[(0,1)],[(0,1),(1,2),(2,3)]]
fixtures += [[(i,j),(j,k),(i,k)] for i,j,k in combinations(range(8),3) if len({i//2,j//2,k//2})==3]
for _ in range(36):
    path=[rng.randrange(8)]
    for k in range(3): path.append(rng.choice([i for i in range(8) if i//2!=path[-1]//2]))
    if path[-1]//2!=path[0]//2:
        fixtures.append(list(zip(path,path[1:]+path[:1])))
fixtures += [[(0,2),(2,4),(0,4)]*2,[(0,2),(2,4),(0,4),(0,6),(4,6),(0,4)]]
for es in fixtures:
    ts=list(wire_terms(es)); flat=sum(w for w,_ in ts)
    ck(flat==exact_direct(es,[I]*len(es)))
    for _ in range(8):
        vs=[rng.choice(units) for e in es]
        val=exact_wire(ts,vs)
        ck(val==exact_direct(es,vs)); ck(abs(val)<=flat)
        # Vertex-gauge changes preserve each closed holonomy trace.
        gs={i:rng.choice(units) for e in es for i in e}
        changed=[mul(mul(gs[u],v),inv(gs[z])) for (u,z),v in zip(es,vs)]
        # Our oriented product is V_(u,z), transforms by g_u V g_z^-1.
        ck(exact_wire(ts,changed)==val)
        vs0=[(0,*(rng.randrange(-3,4) for _ in range(3))) for e in es]
        for _,ls in ts:
            for walk in ls:
                j=holjet(walk,vs0)
                wind=tuple(sum(s*vs0[k][i] for k,s in walk) for i in range(4))
                ck(j[0]==I and j[1]==wind and j[2][0]==-Q(sum(x*x for x in wind),2))
                # A gauge gradient has zero winding in each closed wire.
                pot={i:rng.randrange(-5,6) for e in es for i in e}
                ck(sum(s*(pot[es[k][1]]-pot[es[k][0]]) for k,s in walk)==0)
print(f'{checks} exact assertions PASS')
