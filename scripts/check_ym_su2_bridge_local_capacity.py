#!/usr/bin/env python3
"""Exact native spatial pair/bridge incidence and SU(2) affine score checks.
No continuous-group integration or physical uniform residual certificate.
"""
from itertools import product
from random import Random
import sympy as S


def mul(a,b):
    w,x,y,z=a; v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,
            w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)


def inv(a): return (a[0],-a[1],-a[2],-a[3])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def word(xs):
    z=(1,0,0,0)
    for x in xs: z=mul(z,x)
    return z


def run():
    count=0
    rng=Random(1205)
    units=[tuple(s*int(i==j) for i in range(4)) for j in range(4) for s in (-1,1)]
    basis=units[1::2]
    for n in (4,6,8):
        sites=list(product(range(n),repeat=3))
        edges=[(x,i) for x in sites for i in range(3)]
        def shift(x,i): return tuple((v+int(j==i))%n for j,v in enumerate(x))
        owner={e:e for e in edges}
        pairs=set()
        for x in sites:
            if all(v%2==0 for v in x):
                for i in range(3):
                    a,b=(x,i),(shift(x,i),i)
                    owner[b]=a; pairs.add(a)
        adj={e:set() for e in set(owner.values())}
        hits={e:0 for e in adj}
        for x in sites:
            for i in range(3):
                for j in range(i+1,3):
                    es=((x,i),(shift(x,i),j),(shift(x,j),i),(x,j))
                    os=[owner[e] for e in es]
                    assert len(set(os))==4; count+=1
                    for a in os:
                        hits[a]+=1; adj[a].update(b for b in os if a!=b)
        colors={}
        for e in sorted(adj):
            assert hits[e]==(8 if e in pairs else 4); count+=1
            assert len(adj[e])<=(24 if e in pairs else 12); count+=1
            used={colors[f] for f in adj[e] if f in colors}
            colors[e]=next(i for i in range(25) if i not in used)
        for e,ns in adj.items():
            assert all(colors[e]!=colors[f] for f in ns); count+=1
    # All staple terms are linear in one native relative quaternion, even
    # for the fixed-product pair U0=W V^-1, U1=V and inverse occurrences.
    for _ in range(256):
        W=rng.choice(units)
        terms=[(rng.choice(units),rng.choice(units),rng.randrange(4)) for i in range(12)]
        def trace(v):
            u=mul(W,inv(v))
            q=(v,inv(v),u,inv(u))
            return sum(word((a,q[t],b))[0] for a,b,t in terms)
        coeff=tuple(trace(v) for v in basis)
        assert dot(coeff,coeff)<=144; count+=1
        for v in units:
            assert trace(v)==dot(coeff,v); count+=1
        # Affinity also holds for an arbitrary integer quaternion, not just Q8.
        v=tuple(rng.randrange(-5,6) for _ in range(4))
        assert trace(v)==dot(coeff,v); count+=1
    theta,b=S.symbols('theta b', real=True)
    logp=b*S.cos(theta)+2*S.log(S.sin(theta))
    assert S.simplify(S.diff(logp,theta)*S.sin(theta)-(2*S.cos(theta)-b*S.sin(theta)**2))==0; count+=1
    u=S.symbols('u',real=True)
    assert S.diff(2*u-b*(1-u*u),u)==2+2*b*u; count+=1
    print('PASS',count,'exact incidence/affinity/radial identities; not continuous Haar or physical gap')

if __name__=='__main__': run()
