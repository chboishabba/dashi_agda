"""Exact finite controls of exterior-bit cancellation and local projection.
Not an execution of continuous Wilson or the analytic halo theorem.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from collections import defaultdict

checks=0
def check(ok):
    global checks
    assert ok
    checks+=1

# Arbitrary correlated full readout Q=(q0,q1), local q0; extra hidden V.
# Conditional replicas share q0, not q1. Exact projection localization identity.
rng=Random(522)
for _ in range(300):
    states=list(product((0,1),repeat=3)); w=[rng.randrange(1,12) for s in states]
    z=sum(w); mu=dict(zip(states,map(lambda x:F(x,z),w)))
    f={s:F(rng.randrange(-5,6),3) for s in states}
    qmass=defaultdict(F); qsum=defaultdict(F); cmass=defaultdict(F); csum=defaultdict(F)
    for s,p in mu.items():
        q=s[:2]; c=s[0]; qmass[q]+=p;qsum[q]+=p*f[s];cmass[c]+=p;csum[c]+=p*f[s]
    m={q:qsum[q]/p for q,p in qmass.items()}; local={c:csum[c]/p for c,p in cmass.items()}
    g={q:(1 if m[q]>=local[q[0]] else -1) for q in m}
    l1=sum(p*abs(m[q]-local[q[0]]) for q,p in qmass.items())
    l2=sum(p*(m[q]-local[q[0]])**2 for q,p in qmass.items())
    s1=s2=F(0)
    for u,v in product(states,repeat=2):
        if u[0]!=v[0]:continue
        p=mu[u]*mu[v]/cmass[u[0]]
        s1+=p*(f[u]-f[v])*(g[u[:2]]-g[v[:2]])/2
        s2+=p*(f[u]-f[v])*(m[u[:2]]-m[v[:2]])/2
    check(l1==s1);check(l2==s2);check(l1*l1<=l2)

# Spin 0 is one exterior bit; other spins are frozen interior values.
# Positive even factors, including hyperedges, arbitrary coefficients.
# Expand into min+active. Disconnected active terms cancel exactly.
scopes=[(0,1),(1,2),(2,3),(3,4),(0,2,3),(1,3,4)]
spins=list(product((-1,1),repeat=5))
for _ in range(120):
    factors=[]
    for scope in scopes:
        table={}
        for a in product((-1,1),repeat=len(scope)):
            key=min(a,tuple(-v for v in a))
            if key not in table:table[key]=rng.randrange(1,8)
        factors.append((scope,table,min(table.values())))
    direct=0;expanded=0;disconnected=0;connected_weight=0;total=0
    for sig in spins:
        values=[t[min(tuple(sig[i] for i in s),tuple(-sig[i] for i in s))] for s,t,_ in factors]
        wt=1
        for v in values:wt*=v
        direct+=wt*sig[4]*sig[0];total+=wt
    for mask in product((0,1),repeat=len(factors)):
        reached={4}
        changed=True
        while changed:
            before=len(reached)
            for b,(scope,_,_) in zip(mask,factors):
                if b and reached.intersection(scope):reached.update(scope)
            changed=len(reached)>before
        conn=0 in reached; signed=weight=0
        for sig in spins:
            wt=1
            for b,(scope,t,base) in zip(mask,factors):
                a=tuple(sig[i] for i in scope); v=t[min(a,tuple(-i for i in a))]
                wt*=v-base if b else base
            signed+=wt*sig[4]*sig[0];weight+=wt
            if not conn:
                flipped=tuple(-v if i in reached else v for i,v in enumerate(sig))
                wt2=1
                for b,(scope,t,base) in zip(mask,factors):
                    a=tuple(flipped[i] for i in scope);v=t[min(a,tuple(-i for i in a))]
                    wt2*=v-base if b else base
                check(wt2==wt);check(flipped[0]==sig[0] and flipped[4]==-sig[4])
        expanded+=signed
        if conn:connected_weight+=weight
        else:check(signed==0);disconnected+=signed
    check(expanded==direct);check(disconnected==0);check(abs(direct)<=connected_weight<=total)

# Distance-to-boundary charging: each ball chain reaching outside consumes
# at least its endpoint distance in radius budget, including an exterior bit.
for R in range(3,13):
    for x in range(1,R):
        for r in range(3):
            for centers in product(range(1,R),repeat=2):
                for radii in product(range(1,4),repeat=2):
                    u,v=centers;ru,rv=radii
                    if abs(x-u)<=r+ru and abs(u-v)<=ru+rv and min(v,R-v)<=rv:
                        check(min(x,R-x)<=r+2*(ru+rv))
print(f'{checks} exact assertions PASS')
