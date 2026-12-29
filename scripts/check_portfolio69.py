from itertools import product, combinations
from random import Random
from fractions import Fraction as Q
from collections import defaultdict
from math import comb, factorial
r=Random(69)
counts=defaultdict(int)
# A diagram is a collection of total maps between finite tagged contexts.
def stable(fibres, arrows, colors):
    P={v:set() for F in fibres for v in F}
    for k,(a,b,f) in enumerate(arrows):
        for x,y in f.items(): P[y].add((k,x))
    while True:
        sig={v:(colors[v],tuple((k,colors[f[v]]) for k,(a,b,f) in enumerate(arrows) if v in f),tuple(sorted({(k,colors[x]) for k,x in P[v]}))) for v in colors}
        names={}; new={v:names.setdefault(s,len(names)) for v,s in sig.items()}
        if len(set(new.values()))==len(set(colors.values())):return new
        colors=new

def prune(S,arrows):
    S=set(S)
    while True:
        R=S.copy()
        for a,b,f in arrows:
            R-={x for x,y in f.items() if x in S and y not in S}
            R-={y for y in b if y in S and not any(x in S and z==y for x,z in f.items())}
        if S==R:return S
        S=R

def refines(p,q):
    return all(p[x]!=p[y] or q[x]==q[y] for x in p for y in p)

def partitions(F):
    if not F:yield {};return
    a,*B=F
    for p in partitions(B):
        for k in range(max(p.values(),default=-1)+2):yield {a:k,**p}

def valid(p,arrows):
    for a,b,f in arrows:
        if any(p[x]==p[y] and p[f[x]]!=p[f[y]] for x in a for y in a):return False
        if any(p[x]==p[y] and {p[z] for z in a if f[z]==x}!={p[z] for z in a if f[z]==y} for x in b for y in b):return False
    return True
for _ in range(300):
    F=[list(range(3)),list(range(3,6))]; arrows=[]
    for k in range(r.randrange(1,5)):
        a,b=r.sample(F,2) if r.randrange(2) else (r.choice(F),r.choice(F))
        arrows.append((a,b,{x:r.choice(b) for x in a}))
    obs={x:2*i+r.randrange(2) for i,A in enumerate(F) for x in A}
    p=stable(F,arrows,obs);assert refines(p,obs) and valid(p,arrows)
    for u,v in product(*[list(partitions(A)) for A in F]):
        q=u|{x:y+3 for x,y in v.items()}
        if refines(q,obs) and valid(q,arrows):assert refines(q,p)
    C=[set(p[x] for x in A) for A in F]; qa=[(C[F.index(a)],C[F.index(b)],{p[x]:p[y] for x,y in f.items()}) for a,b,f in arrows]
    for mask in range(1<<len(set(p.values()))):
        S={z for z in p.values() if mask>>z&1};assert prune({x for x in p if p[x] in S},arrows)=={x for x in p if p[x] in prune(S,qa)}
        counts['saturated_pullbacks']+=1
    counts['partition_oracles']+=1
# Minimum packet on triple source, all three row domains forced, equals min cover.
for _ in range(300):
    n=r.randrange(1,4); triples=list(product(range(n),repeat=3)); ts=r.sample(triples,r.randrange(1,min(len(triples),10)+1));m=len(ts)
    A=list(range(m)); B=[list(range(m+i*n,m+(i+1)*n)) for i in range(3)]; maps=[(A,b,{x:b[ts[x][i]] for x in A}) for i,b in enumerate(B)]
    target=set(sum(B,[])); feasible=[]; exact=[]
    for mask in range(1<<m):
        S={i for i in A if mask>>i&1}; P=S|target
        if S and prune(P,maps)==P:feasible.append(len(S))
        if len(S)==n and all(len({ts[j][i] for j in S})==n for i in range(3)):exact.append(S)
    assert bool(exact)==(bool(feasible) and min(feasible)==n)
    counts['triple_cover_oracles']+=1
# NS energy partitions: use exact rational w,F; local optimum computed by KKT bisection via active-set enumeration.
def optimum(w,f):
    mass=sum(f); n=len(f)
    if mass>Q(n,2):return optimum(w,[1-x for x in f])
    pos=[i for i,x in enumerate(w) if x];
    if mass>=Q(len(pos),2):return sum(w)/4
    if mass==0:return Q(0)
    for k in range(1,len(pos)+1):
        S=sorted(pos,key=lambda i:w[i],reverse=True)[:k]; q=(k-2*mass)/sum(1/w[i] for i in S)
        if q>=0 and all(w[i]>=q for i in S) and all(w[i]<=q for i in pos if i not in S):
            y=[max(Q(0),(1-q/x)/2) if x else Q(0) for x in w]; assert sum(y)==mass
            return sum(x*t*(1-t) for x,t in zip(w,y))
    raise AssertionError('allocation')
for _ in range(500):
    w=[Q(r.randrange(10),5) for _ in range(8)]; f=[Q(r.randrange(11),10) for _ in w]; actual=sum(x*y*(1-y) for x,y in zip(w,f)); prev=None
    for k in (8,4,2,1):
        val=0;bound=0
        for i in range(0,8,k):
            W=w[i:i+k];F=f[i:i+k]; wm=sum(W)/k;fm=sum(F)/k
            val+=optimum(W,F);bound+=wm*sum((y-fm)**2 for y in F)+sum(abs(x-wm) for x in W)/4
        assert actual<=val<=actual+bound
        if prev is not None:assert val<=prev
        prev=val
    assert prev==actual;counts['energy_refinement']+=1
# Cyclotomic relative-trace product using Q(omega), omega²=-omega-1.
def add(x,y):return(x[0]+y[0],x[1]+y[1])
def mul(x,y):a,b=x;c,d=y;return(a*c-b*d,a*d+b*c-b*d)
def rot(x,k):
    for _ in range(k%3):x=(-x[1],x[0]-x[1])
    return x
def conj(x):return(x[0]-x[1],-x[1])
def pmul(x,y):
    L=len(x);out=[(0,0)]*L
    for i,a in enumerate(x):
        for j,b in enumerate(y):q,t=divmod(i+j,L);out[t]=add(out[t],rot(mul(a,b),q))
    return out
def plus(x,y):return list(map(add,x,y))
def shift(x):return [rot(x[-1],1)]+x[:-1]
def pc(x):
    L=len(x);out=[(0,0)]*L
    for i,a in enumerate(x):q,t=divmod(-i,L);out[t]=rot(conj(a),q)
    return out
for _ in range(300):
    L=3**r.randrange(1,4);c=[(r.randrange(-3,4),r.randrange(-3,4)) for i in range(L)];d=[(r.randrange(-3,4),r.randrange(-3,4)) for i in range(L)];a,b,e=[c[i::3] for i in range(3)];f,g,h=[d[i::3] for i in range(3)]
    assert pmul(c,d)[::3]==plus(pmul(a,f),shift(plus(pmul(b,h),pmul(e,g))))
    assert pmul(c,pc(d))[::3]==plus(plus(pmul(a,pc(f)),pmul(b,pc(g))),pmul(e,pc(h)))
    counts['trace_products']+=1
# Reversible chain support vs weights: block-symmetric joint stationary measure.
for _ in range(300):
    # uniform four states, block coupling: symmetric row sums and lumpability
    a,b,c=[Q(r.randrange(1,8),100) for _ in range(3)]; t=1-a-b-c
    K=[[t,a,b,c],[a,t,c,b],[b,c,t,a],[c,b,a,t]];f=[Q(r.randrange(-9,10),3) for _ in range(4)];p=[(f[i//2*2]+f[i//2*2+1])/2 for i in range(4)];d=[x-y for x,y in zip(f,p)]
    E=lambda v:sum(K[i][j]*(v[i]-v[j])**2 for i in range(4) for j in range(4))/8
    assert E(f)==E(p)+E(d)
    counts['weighted_lumping']+=1
# Gevrey inverse recurrence: exact formal Taylor coefficients in one variable.
for _ in range(200):
    delta=Q(r.randrange(1,5));A=Q(r.randrange(1,6));C=Q(r.randrange(1,4));D=C*(1+2*A/delta);h=[delta]+[Q(r.choice([-1,1]))*A*C**j*factorial(j) for j in range(1,9)];g=[1/delta]
    for m in range(1,9):g.append(-sum(h[j]*g[m-j] for j in range(1,m+1))/h[0]);assert abs(g[m])<=D**m*factorial(m)/delta
    counts['gevrey_inverse']+=1
print(dict(counts),'total',sum(counts.values()))
