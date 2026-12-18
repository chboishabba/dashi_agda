#!/usr/bin/env python3
"""Exact independent active/passive shell regression, no external dependencies."""
from itertools import product, permutations
from fractions import Fraction as Q
from math import prod
from collections import defaultdict
from random import Random

V=((1,1,1),(1,0,-1),(1,-2,1)); E=(0,1,3); W=(2,3,1)

def sites(d): return list(product(range(3),repeat=d))
def shell(e): return sum(E[j] for j in e)
def transform(x,d,inverse=False):
    if inverse:
        return {p:sum(x[e]*prod(Q(W[j]*V[j][a],6) for j,a in zip(e,p)) for e in x) for p in sites(d)}
    return {p:sum(x[e]*prod(V[j][a] for j,a in zip(p,e)) for e in x) for p in sites(d)}

def run(x,k,r,ops):
    for tag,op in ops:
        if tag=='h':
            z=transform(x,k+r); x=transform({e:v*op(shell(e)) for e,v in z.items()},k+r,True)
        else: x={p:x[op(p[:k])+p[k:]] for p in x}
    return x

def block(u,k,s,ops):
    z=transform(u,k)
    for tag,op in ops:
        if tag=='h': z={e:v*op(s+shell(e)) for e,v in z.items()}
        else:
            x=transform(z,k,True); z=transform({p:x[op(p)] for p in x},k)
    return transform(z,k,True)

def hat(u): return tuple(sum(a*b for a,b in zip(row,u)) for row in V)
def pair_table(f,g,p):
    z={(0,0):Q(1)}
    for i,(u,v) in enumerate(zip(f,g)):
        a,b=hat(u),hat(v); nxt=defaultdict(Q)
        for (s,t),c in z.items():
            for j,k in product(range(3),repeat=2):
                if i<len(p): w=Q(W[j]*V[j][p[i]]*W[k]*V[k][p[i]],36)*a[j]*b[k]
                else: w=Q(W[j],6)*a[j]*b[k] if j==k else 0
                if w: nxt[s+E[j],t+E[k]]+=c*w
        z={key:w for key,w in nxt.items() if w}
    return z

def mass(blocks,fs,p,k,r):
    total=0; pa,pb=p[:k],p[k:]
    for a,b in product(range(len(fs)),repeat=2):
        z=pair_table(fs[a],fs[b],pb)
        total+=sum(w*sum(blocks[a,s][i]*blocks[b,t][i] for i in sites(k) if i[:len(pa)]==pa) for (s,t),w in z.items())
    return total

def main():
    rng=Random(76); cases=0; routes=0; symmetry=0
    # Independent direct graph stencil for original coordinate actions.
    def lap(x,p): return sum(x[p]-x[p[:i]+(j,)+p[i+1:]] for i,v in enumerate(p) for j in (v-1,v+1) if 0<=j<3)
    X={p:rng.randrange(-9,10) for p in sites(3)}
    for perm in permutations(range(3)):
        for flips in product(range(2),repeat=3):
            g=lambda p:tuple(2-p[i] if f else p[i] for i,f in zip(perm,flips))
            Y={p:X[g(p)] for p in X}
            for p in X: assert lap(Y,p)==lap(X,g(p)); symmetry+=1
    delta={(0,):1,(1,):0,(2,):0}; cycle=lambda p:((p[0]+1)%3,)
    assert lap({p:delta[cycle(p)] for p in delta},(1,))!=lap(delta,cycle((1,)))
    for k,r in [(1,0),(1,1),(1,2),(1,3),(2,1),(2,2)]:
        fs=[tuple(tuple(Q(rng.randrange(-2,3),rng.randrange(1,4)) for _ in range(3)) for _ in range(r)) for _ in range(2)]
        us=[{p:Q(rng.randrange(-2,3),rng.randrange(1,4)) for p in sites(k)} for _ in fs]
        # Noncommuting cyclic position action and scalar shell multipliers.
        rot=lambda p:((p[0]+1)%3,)+p[1:]
        ops=[('h',lambda s:Q((-1)**s,s+1)),('g',rot),('h',lambda s:3-s),('g',rot),('h',lambda s:1+s)]
        dense={p:sum(u[p[:k]]*prod(f[i][a] for i,a in enumerate(p[k:])) for u,f in zip(us,fs)) for p in sites(k+r)}
        expected=run(dense,k,r,ops)
        blocks={(a,s):block(u,k,s,ops) for a,u in enumerate(us) for s in range(3*r+1)}
        for n in range(k+r+1):
            for p in sites(n):
                got=mass(blocks,fs,p,k,r)
                assert got==sum(x*x for q,x in expected.items() if q[:n]==p); cases+=1
                if n<k+r:
                    assert got==sum(mass(blocks,fs,p+(a,),k,r) for a in range(3)); routes+=1
        print(f'k={k} r={r}: all prefixes PASS',flush=True)
    # Depth 63: one active cyclic coordinate and 62 passive eigenmode axes.
    k,r=1,62; fs=[((1,0,-1),)*r]; u={(0,):Q(2),(1,):Q(-1),(2,):Q(3)}
    rot=lambda p:((p[0]+1)%3,)
    ops=[('h',lambda s:Q((-1)**s,s+1)),('g',rot),('h',lambda s:3-s),('g',rot)]
    blocks={(0,s):block(u,k,s,ops) for s in range(3*r+1)}
    # Independent active-only physical evolution with h shifted by r.
    expected=run(u,k,0,[(tag,(lambda s,h=op:h(s+r)) if tag=='h' else op) for tag,op in ops])
    for p in [(),(0,),(1,),(2,),(0,)+(0,)*31,(2,)+(2,)*62,(1,1)]:
        pa,pb=p[:k],p[k:]
        want=sum(x*x for i,x in expected.items() if i[:len(pa)]==pa)* (0 if 1 in pb else 2**(r-len(pb)))
        assert mass(blocks,fs,p,k,r)==want
    print('depth=63, k=1: 7 analytic mixed-operation cylinder controls PASS',flush=True)
    print(f'PASS {symmetry} signed coordinate stencil checks, {cases} exact mixed-sequence masses, {routes} partitions; cyclic obstruction')

if __name__=='__main__': main()
