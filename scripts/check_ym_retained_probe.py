#!/usr/bin/env python3
"""P41 endpoint incidence and conditional projection algebra; finite controls only."""
from itertools import product
from fractions import Fraction as F
from collections import defaultdict

checks=0
counts=defaultdict(int)
def check(ok,tag):
    global checks
    assert ok, tag
    checks+=1; counts[tag]+=1

for L,d in ((4,2),(5,3),(6,4),(7,4),(8,5),(9,5)):
    planes=set(range(0,L,d)); coords=list(product(range(L),repeat=4))
    def step(x,i,s=1):return tuple((v+s*(j==i))%L for j,v in enumerate(x))
    def on(x):return any(t in planes for t in x)
    def ends(e):return e[0],step(*e)
    def kept(e):return all(on(x) for x in ends(e))
    def active(e):return on(e[0]) and not on(step(*e))
    def face(x,i,j):return ((x,i),(step(x,i),j),(step(x,j),i),(x,j))
    inc=defaultdict(list)
    for x in coords:
        for i in range(4):
            for j in range(i+1,4):
                p=face(x,i,j)
                for e in p:inc[e].append(p)
    for x in coords:
        if not on(x):continue
        for j in range(4):
            e=(x,j)
            if not kept(e):continue
            ps=[p for p in inc[e] if all(kept(f) for f in p) and sum(f[0]==x for f in p)==1]
            check(bool(ps),'retained_only_probe')
            # Find upper-plane p with two incoming crossings and an internal opposite link.
            for i in range(4):
                if i==j or x[i] not in planes:continue
                y=step(x,i,-1); z=step(y,j)
                if on(y) or on(z):continue
                if any(on(step(t,k,-1)) for t in (y,z) for k in range(4)):continue
                p=face(y,min(i,j),max(i,j)); v=(y,j)
                check(e in p and v in p and not kept(v),'upper_probe')
                check(all(not any(active(f) for f in q) for q in inc[v]),'orthogonal_probe')
                check([q for q in inc[v] if any(kept(f) and f[0]==x for f in q)]==[p],'unique_mixed_probe')

# Projection against a complete score subspace: orthogonal residual may survive.
# Coordinates 0,1 are score directions, 2,3 are the orthogonal complement.
for a in product(range(-2,3),repeat=4):
    for b in product(range(-1,2),repeat=4):
        inner=lambda x,y:sum(s*t for s,t in zip(x,y))
        pa=a[:2]+(0,0); ra=(0,0)+a[2:]; pb=b[:2]+(0,0); rb=(0,0)+b[2:]
        check(inner(a,b)==inner(pa,pb)+inner(ra,rb),'covariance_split')
        check(inner(pa,rb)==0,'orthogonality')
        check(inner(ra,b)**2<=inner(ra,ra)*inner(b,b),'residual_dual')
        # Arbitrary approximate score lifts; complete-square error.
        u=(b[0],b[1],0,0); v=(a[0],a[1],0,0)
        err_a=tuple(x-y for x,y in zip(pa,u));err_b=tuple(x-y for x,y in zip(pb,v))
        app=inner(pa,v)+inner(u,pb)-inner(u,v)
        check(inner(pa,pb)-app==inner(err_a,err_b),'mixed_error')

# Finite two-bit model: a common orthogonal latent variable may correlate
# disjoint observed stencils despite zero projected cross covariance.
for rho in (F(1,10),F(1,2),F(9,10)):
    law={(x,y): (1+rho*x*y)/4 for x,y in product((-1,1),repeat=2)}
    check(sum(law.values())==1,'latent_control')
    check(sum(w*x*y for (x,y),w in law.items())==rho,'latent_control')
# Both-sign crossing graph: complete regular face square and unique mixed probes.
for L,d in ((6,5),(7,6),(8,5),(9,5)):
    planes=set(range(0,L,d)); coords=list(product(range(L),repeat=4))
    def step(x,i,s=1):return tuple((v+s*(j==i))%L for j,v in enumerate(x))
    def on(x):return any(t in planes for t in x)
    def kept(e):return on(e[0]) and on(step(*e))
    def face(x,i,j):return ((x,i),(step(x,i),j),(step(x,j),i),(x,j))
    inc=defaultdict(list)
    for x in coords:
        for i in range(4):
            for j in range(i+1,4):
                p=face(x,i,j)
                for e in p:inc[e].append(p)
    for y in coords:
        if on(y):continue
        for i in range(4):
            for sign in (-1,1):
                if not on(step(y,i,sign)):continue
                for j in range(4):
                    for k in range(j+1,4):
                        if i in (j,k):continue
                        vs=(y,step(y,j),step(y,k),step(step(y,j),k))
                        if any(on(v) for v in vs):continue
                        if any({(h,t) for h in range(4) for t in (-1,1) if on(step(v,h,t))}!={(i,sign)} for v in vs):continue
                        es=((y,j),(step(y,j),k),(step(y,k),j),(y,k))
                        for e in es:
                            mixed=[p for p in inc[e] if any(kept(f) for f in p)]
                            check(len(mixed)==1,'full_crossing_unique')
                            check(all(not on(f[0]) for f in (e,)),'full_crossing_unique')
                        retained=face(step(y,i,sign),j,k)
                        check(all(kept(e) for e in retained),'retained_cycle')

# Covariant loop telescoping, fixed-holonomy dual and Cauchy bound in
# rational orthogonal sign transports (not an SU(N) continuum integral).
rots=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
def had(a,b):return tuple(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sq(a):return sum(x*x for x in a)
for ts in product(rots,repeat=4):
    H=(1,1,1)
    for t in ts:H=had(H,t)
    for z0 in product((-1,0,1),repeat=3):
        zs=[z0,z0[::-1],tuple(-v for v in z0),(0,0,0)]
        d=[sub(zs[i],had(ts[i],zs[(i+1)%4])) for i in range(4)]
        def J(vs):
            P=(1,1,1); total=(0,0,0)
            for t,v in zip(ts,vs):total=add(total,had(P,v));P=had(P,t)
            return total
        check(J(d)==sub(z0,had(H,z0)),'cycle_telescoping')
        cur=[z0,(1,0,0),(0,-1,0),(0,0,1)]
        res=[sub(a,b) for a,b in zip(cur,d)]
        proj=lambda a:tuple(x if h==1 else 0 for x,h in zip(a,H))
        check(proj(J(cur))==proj(J(res)),'cycle_fixed')
        check(sq(proj(J(cur)))<=4*sum(sq(v) for v in res),'cycle_dual')
print('P41 exact finite controls:',checks,'PASS',dict(counts))
