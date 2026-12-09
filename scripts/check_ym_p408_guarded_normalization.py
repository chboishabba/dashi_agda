"""Original Wilson incidence and finite normalized guard-square controls.
No continuous Wilson integration or physical spectral estimate.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from collections import defaultdict

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

# A periodic 4D source. Spatial sides divisible by b; two temporal arcs.
# Actual P.98 reference skeleton, then keep whole components meeting S.
for sides,b in [((24,4,4,4),2), ((36,6,6,6),3)]:
    sites=list(product(*(range(L) for L in sides)))
    def step(x,i):
        return tuple((v+(j==i))%L for j,(v,L) in enumerate(zip(x,sides)))
    def arc(x):
        return 0 if 0<x[0]<sides[0]//2 else 1
    cut={0,sides[0]//2}
    es={(x,i) for x in sites for i in range(4) if all(x[j]%b==0 for j in range(4) if j!=i)}
    par={e:e for e in es}
    def root(e):
        while par[e]!=e:
            par[e]=par[par[e]]; e=par[e]
        return e
    faces=[]
    for x in sites:
        for i,j in combinations(range(4),2):
            p=((x,i),(step(x,i),j),(step(x,j),i),(x,j))
            faces.append(p)
            q=[e for e in p if e in es]
            if len(q)==2: par[root(q[0])]=root(q[1])
            check(len(q)<=2)
    members=defaultdict(set); blanket=defaultdict(set)
    for e in es: members[root(e)].add(e)
    for p in faces:
        roots={root(e) for e in p if e in es}
        check(len(roots)<=1)
        for c in roots: blanket[c].update(p)
    for c,m in members.items(): check(len(m) in (1,8))
    # Whole marks at two separated time intervals; include shifted right mark.
    t0=sides[0]//4; t1=3*sides[0]//4
    marked=[]
    for t in (t0,t1,t1+1):
        marked.append({((t,0,0,0),0),((t,0,0,0),1),((t+1,0,0,0),1),((t,1,0,0),0)})
    # The guard uses the exact P.98 component blankets (a fixed stencil).
    holes={x for M in marked for x,i in M}
    for M in marked:
        for c in {root(e) for e in M if e in es}:
            holes.update(x for x,i in blanket[c])
    check(not any(x[0] in cut for x in holes))
    S={(x,i) for x in sites for i in range(4) if x[0] in cut or (x not in holes and any(x[j]%b==0 for j in range(4)))}
    active={c for c,m in members.items() if not (m&S)}
    for p in faces:
        check(len({arc(x) for x,i in p if (x,i) not in S})<=1)
    for M in marked:
        check(not (M&S))
        generated=(M-es)|{e for e in M&es if root(e) not in active}
        for c in {root(e) for e in M&es if root(e) in active}:
            generated |= blanket[c]-members[c]
        check(not (generated&S))
        check(len({arc(x) for x,i in generated})<=1)
    for c in active:
        check(not (members[c]&S))
        check(len({arc(x) for x,i in members[c]})==1)

# Exact two-stage normalized law: (s, rL, uL, rR, uR).
# uL/uR are P.98-like interior component variables; no S dependence of
# their marked conditional law given the intermediate retained inventory.
xs=list(product(range(2),repeat=5))
for seed in range(1,13):
    def weight(x):
        s,r,u,t,v=x
        return (1+s+seed%3)*(1+(s+r+seed)%5)*(1+(r+2*u+seed)%4)*(1+(2*s+t+seed)%5)*(1+(t+v+seed)%4)
    def F(x): return Q(2*x[2]-x[1]+seed,7)
    def G(x): return Q(3*x[4]+x[3]-seed,5)
    def flip(x): return (1-x[0],)+x[1:]
    def mid(x): return x[0],x[1],x[3]
    def avg(indices,fn):
        return sum(Q(weight(x))*fn(x) for x in indices)/sum(weight(x) for x in indices)
    groups={k:[x for x in xs if mid(x)==k] for k in product(range(2),repeat=3)}
    slabs={s:[x for x in xs if x[0]==s] for s in range(2)}
    f={k:avg(xx,F) for k,xx in groups.items()}; g={k:avg(xx,G) for k,xx in groups.items()}
    tilt=lambda x:Q(weight(flip(x)),weight(x))
    a={k:avg(xx,tilt) for k,xx in groups.items()}
    for k,xx in groups.items():
        check(f[k]==f[(1-k[0],)+k[1:]])
        check(g[k]==g[(1-k[0],)+k[1:]])
        check(avg(xx,lambda x:tilt(x)*F(x))==a[k]*f[k])
        check(avg(xx,lambda x:tilt(x)*F(x)*G(x))==a[k]*f[k]*g[k])
    for s,xx in slabs.items():
        z=avg(xx,tilt)
        for H,Hr in [(F,lambda x:f[mid(x)]),(G,lambda x:g[mid(x)]),(lambda x:F(x)*G(x),lambda x:f[mid(x)]*g[mid(x)])]:
            check(avg(xx,H)==avg(xx,Hr))
            check(avg(xx,lambda x:tilt(x)*H(x))/z==avg(slabs[1-s],H))
            check(avg(xx,lambda x:(tilt(x)/z-1)*H(x))==avg(xx,lambda x:(a[mid(x)]/z-1)*Hr(x)))
        check(avg(xx,lambda x:F(x)*G(x))==avg(xx,F)*avg(xx,G))
    check(avg(xs,lambda x:F(x)*G(x))-avg(xs,F)*avg(xs,G)==avg(xs,lambda x:avg(slabs[x[0]],F)*avg(slabs[x[0]],G))-avg(xs,F)*avg(xs,G))

# Negative control: an interior mark acquires a direct S dependence when
# the intermediate eliminated component sees the separator.
w=lambda s,u: 3 if s==u else 1
f=lambda s:Q(w(s,1),w(s,0)+w(s,1))
check(f(0)==Q(1,4) and f(1)==Q(3,4))
check(f(0)!=f(1))
print(f'{checks} exact assertions PASS')
