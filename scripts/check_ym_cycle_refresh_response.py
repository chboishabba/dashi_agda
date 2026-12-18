#!/usr/bin/env python3
"""P.42 finite exact controls; not continuous Wilson/Bochner integration."""
from fractions import Fraction as F
from itertools import product, permutations
from random import Random
from math import prod
checks=0

def check(b):
    global checks
    assert b
    checks+=1

# Anchored forest chart: two exterior roots, two free vertices, one unanchored
# component. Test the exact ordered reconstruction and measure bijection in S3.
G=list(permutations(range(3))); I=tuple(range(3))
def mul(a,b): return tuple(a[b[i]] for i in range(3))
def inv(a): return tuple(a.index(i) for i in range(3))
# roots 0,1; tree edges 0->2 and 3->1; chord 2->3; parallel path via 2->1.
# An independent tree 4->5 with no exterior root; root 4 fixed by convention.
seen=set()
for u in product(G,repeat=5):
    h={0:I,1:I,2:u[0],3:inv(u[1]),4:I,5:u[4]}
    edges=[(0,2),(3,1),(2,3),(2,1),(4,5)]
    z=tuple(mul(mul(h[a],v),inv(h[b])) for (a,b),v in zip(edges,u))
    check(z[0]==z[1]==z[4]==I)
    recovered=tuple(mul(mul(inv(h[a]),v),h[b]) for (a,b),v in zip(edges,z))
    check(recovered==u)
    key=(h[2],h[3],h[5],z[2],z[3]); check(key not in seen); seen.add(key)
check(len(seen)==6**5)
# Original rooted transport plus a chord between exterior roots retains relative
# data; conjugacy classes separately are not the actual boundary observation.
for a,b,c in product(G,repeat=3):
    check(mul(mul(a,b),c)==mul(a,mul(b,c)))

# Exact finite Hilbert comparison for correlated three-coordinate Gibbs weights.
xs=list(product((-1,1),repeat=3)); n=len(xs); rng=Random(369)
def dot(w,f,h): return sum(a*b*c for a,b,c in zip(w,f,h))
def sub(f,h): return [a-b for a,b in zip(f,h)]
def solve(A,b):
    a=[list(map(F,r))+[F(v)] for r,v in zip(A,b)]
    for i in range(len(a)):
        j=next(j for j in range(i,len(a)) if a[j][i]); a[i],a[j]=a[j],a[i]
        d=a[i][i]; a[i]=[v/d for v in a[i]]
        for j in range(len(a)):
            if i!=j:
                d=a[j][i]; a[j]=[v-d*u for v,u in zip(a[j],a[i])]
    return [r[-1] for r in a]
for _ in range(80):
    w=[F(rng.randrange(1,30)) for x in xs]; z=sum(w); w=[a/z for a in w]
    def proj(f,i):
        out=[F(0)]*n
        for j,x in enumerate(xs):
            ids=[k for k,y in enumerate(xs) if all(x[t]==y[t] for t in range(3) if t!=i)]
            out[j]=sum(w[k]*f[k] for k in ids)/sum(w[k] for k in ids)
        return out
    def L(f):
        ps=[proj(f,i) for i in range(3)]
        return [3*f[j]-sum(p[j] for p in ps) for j in range(n)]
    cols=[L([F(int(i==j)) for i in range(n)]) for j in range(n)]
    A=[[cols[j][i]+w[j] for j in range(n)] for i in range(n)]
    parts=[]
    for i in range(3):
        f=[F(rng.randrange(-7,8),3) for x in xs]; s=sub(f,proj(f,i)); parts.append(s)
        check(proj(s,i)==[0]*n)
    f=[sum(p[j] for p in parts) for j in range(n)]; check(dot(w,f,[1]*n)==0)
    h=solve(A,f); check(L(h)==f)
    budget=sum(dot(w,p,p) for p in parts)
    check(0<=dot(w,f,h)<=budget)
    for _ in range(12):
        u=[F(rng.randrange(-6,7),3) for x in xs]
        check(dot(w,f,u)**2<=budget*dot(w,u,L(u)))
    # A projection of the full mark onto any selected sigma field cannot
    # increase its norm; the conditional zero-mean identity is exact.
    check(dot(w,proj(f,0),proj(f,0))<=dot(w,f,f))

# Stationary two-sided bridge for a positive reversible two-state transfer.
# Exact comparison for a conditional divergence surrogate with zero bridge mean.
for r in [F(i,20) for i in range(1,20)]:
    P=[[ (1+r)/2,(1-r)/2],[(1-r)/2,(1+r)/2]]
    triples=list(product(range(2),repeat=3)); w=[P[y][x]*P[x][z]/2 for y,x,z in triples]
    f=[F(1 if x==0 else -1) for y,x,z in triples]
    h=[]
    for y,x,z in triples:
        den=sum(P[y][a]*P[a][z] for a in range(2))
        h.append(F(1 if x==0 else -1)-sum(P[y][a]*P[a][z]*(1 if a==0 else -1) for a in range(2))/den)
    V=dot(w,h,h); check(V==dot(w,h,f)); check(V<=2*(1-r))
    m=[2*sum(w[i]*h[i] for i,(y,x,z) in enumerate(triples) if x==a) for a in range(2)]
    norm=sum(v*v for v in m)/2; check(norm/(1-r)<=2*V)
    for t in range(1,40):
        check(r**t*(1-r)<=F(1,t+1))
        check(norm*r**t<=2*V/F(t+1))
        check(1/(1-r**t)<=1+1/(t*(1-r)))

# Conditional product chi-square is an exact sum plus nonnegative mixed terms.
for _ in range(150):
    p=[]; q=[]
    for i in range(4):
        a=F(rng.randrange(1,20),20); b=F(rng.randrange(1,20),20)
        p.append((a,1-a)); q.append((b,1-b))
    individual=[sum((b-a)**2/a for a,b in zip(pi,qi)) for pi,qi in zip(p,q)]
    joint=F(0)
    for x in product(range(2),repeat=4):
        a=prod(p[i][x[i]] for i in range(4)); b=prod(q[i][x[i]] for i in range(4)); joint+=(b-a)**2/a
    check(1+joint==prod(1+x for x in individual)); check(joint>=sum(individual))
print(f'{checks} exact assertions PASS')
