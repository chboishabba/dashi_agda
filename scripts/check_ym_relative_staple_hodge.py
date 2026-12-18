#!/usr/bin/env python3
"""Exact finite relative-staple/Hodge controls; no continuous Wilson integration."""
from itertools import combinations, product
from fractions import Fraction as F
from random import Random
import numpy as np

rng=Random(369)
checks=0
def check(b):
    global checks
    assert b
    checks+=1

def qm(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def qc(a): return (a[0],-a[1],-a[2],-a[3])
def norm2(a): return sum(v*v for v in a)
def add(a,b): return tuple(v+w for v,w in zip(a,b))
def neg(a): return tuple(-v for v in a)
I=(F(1),F(0),F(0),F(0))
Q=[tuple(F(s if k==i else 0) for k in range(4)) for i in range(4) for s in (-1,1)]
Q+= [tuple(F(s,2) for s in ss) for ss in product((-1,1),repeat=4)]

def adj(q):
    cols=[]
    for i in range(3):
        v=tuple(F(int(j==i+1)) for j in range(4))
        a=qm(qm(q,v),qc(q)); check(a[0]==0)
        check(all(z.denominator==1 for z in a[1:])); cols.append([int(z) for z in a[1:]])
    return np.array(cols,dtype=np.int64).T
rot={q:adj(q) for q in Q}
for L in (3,4,6):
    xs=list(product(range(L),repeat=4)); N=len(xs); ix={x:n for n,x in enumerate(xs)}
    plus=np.array([[ix[tuple((a+(k==i))%L for k,a in enumerate(x))] for x in xs] for i in range(4)])
    minus=np.argsort(plus,axis=1)
    U=[[rng.choice(Q) for x in xs] for i in range(4)]
    R=np.array([[rot[q] for q in row] for row in U]); Id=np.broadcast_to(np.eye(3,dtype=np.int64),R.shape)
    pairs=list(combinations(range(4),2)); P={}
    for i,j in pairs:
        P[i,j]=[qm(qm(qm(U[i][x],U[j][plus[i,x]]),qc(U[i][plus[j,x]])),qc(U[j][x])) for x in range(N)]
    def p(i,j,x): return P[i,j][x] if i<j else qc(P[j,i][x])
    def T(i,f): return np.einsum('xab,xb->xa',R[i],f[plus[i]])
    def Ts(i,f): return np.einsum('xba,xb->xa',R[i,minus[i]],f[minus[i]])
    def A(i,f): return T(i,f)-f
    def As(i,f): return Ts(i,f)-f
    def wedge(i,f,k):
        out={S:np.zeros((N,3),dtype=np.int64) for S in combinations(range(4),k+1)}
        for S,v in f.items():
            if i not in S: out[tuple(sorted((i,)+S))]+=(-1)**sum(j<i for j in S)*v
        return out
    def interior(i,f,k):
        out={S:np.zeros((N,3),dtype=np.int64) for S in combinations(range(4),k-1)}
        for S,v in f.items():
            if i in S: out[tuple(j for j in S if j!=i)]+=(-1)**S.index(i)*v
        return out
    def d(f,k):
        out={S:np.zeros((N,3),dtype=np.int64) for S in combinations(range(4),k+1)}
        for i in range(4):
            for S,v in wedge(i,{S:A(i,v) for S,v in f.items()},k).items():out[S]+=v
        return out
    def delta(f,k):
        out={S:np.zeros((N,3),dtype=np.int64) for S in combinations(range(4),k-1)}
        for i in range(4):
            for S,v in interior(i,{S:As(i,v) for S,v in f.items()},k).items():out[S]+=v
        return out
    def ip(f,g):return sum(int(np.sum(f[S]*g[S])) for S in f)
    f={S:np.array([[rng.randrange(-3,4) for j in range(3)] for x in xs],dtype=np.int64) for S in pairs}
    lhs=ip(d(f,2),d(f,2))+ip(delta(f,2),delta(f,2))
    lap=sum(int(np.sum(A(i,v)**2)) for i in range(4) for v in f.values())
    comm={S:np.zeros((N,3),dtype=np.int64) for S in pairs}
    for i,j in product(range(4),repeat=2):
        if i==j: continue
        g={S:A(j,As(i,v))-As(i,A(j,v)) for S,v in f.items()}
        for S,v in wedge(j,interior(i,g,2),1).items():comm[S]+=v
    check(lhs==lap+ip(f,comm)); check(lap<=16*ip(f,f))
    # Original backward staple transport, quaternion exact variance and skew part.
    total=F(0); K=F(0); skew=F(0); normal=F(0)
    C={S:np.array([[int(2*z) for z in q[1:]] for q in P[S]],dtype=np.int64) for S in pairs}
    dc=delta(C,2)
    for i in range(4):
        for x in range(N):
            rows=[]
            for j in range(4):
                if j==i: continue
                y=minus[j,x]; b=qc(U[j][y]); rows.extend([p(i,j,x),qm(qm(b,qc(p(i,j,y))),qc(b))])
            qsum=tuple(sum(q[k]-I[k] for q in rows) for k in range(4))
            s=sum(1-q[0] for q in rows)
            pair=sum(1-qm(a,qc(b))[0] for a,b in combinations(rows,2))/6
            check(pair==s-norm2(qsum)/12)
            # delta has a common sign convention matching this skew sum.
            check(tuple(int(2*z) for z in qsum[1:])==tuple(dc[(i,)][x]))
            total+=s; K+=pair; skew+=sum(z*z for z in qsum[1:]); normal+=qsum[0]**2
    E=sum(1-q[0] for row in P.values() for q in row)
    check(total==4*E); check(K==4*E-(skew+normal)/12)
    # Exact commutator transport bound using rotations; verify relative path is the plaquette.
    for i,j in product(range(4),repeat=2):
        if i==j:continue
        for x in range(N):
            y=minus[i,x]; end=plus[j,y]
            a=qm(U[j][x],qc(U[i][end])); b=qm(qc(U[i][y]),U[j][y])
            check(qm(qm(U[i][y],qm(a,qc(b))),qc(U[i][y]))==p(i,j,y))
    # Flat operator sharpness (alternating all axes, transverse 1-form).
    if L%2==0:
        R=Id
        sig=np.array([(-1)**sum(x) for x in xs],dtype=np.int64)
        h={(i,):sig[:,None]*np.array([1 if i==0 else -1 if i==1 else 0,0,0]) for i in range(4)}
        cur=d(h,1); check(ip(delta(cur,2),delta(cur,2))==16*ip(cur,cur))
        # An actual periodic centre-flux configuration: every plaquette -I, every K_e=0.
        Uc=[[I if sum(x[:i])%2==0 else neg(I) for x in xs] for i in range(4)]
        for i,j in pairs:
            for x in range(N):
                q=qm(qm(qm(Uc[i][x],Uc[j][plus[i,x]]),qc(Uc[i][plus[j,x]])),qc(Uc[j][x]))
                check(q==neg(I))
        check(sum(1-qm(neg(I),qc(neg(I)))[0] for _ in range(15))==0)
# Exact independent-colour conditional residual covariance: finite product comparator.
for _ in range(80):
    xs=list(product((0,1),repeat=4)); p=[F(rng.randrange(1,10),10) for _ in range(4)]
    from math import prod
    w=[prod(p[i] if x[i] else 1-p[i] for i in range(4)) for x in xs]
    S=[(0,1),(1,2),(2,3),(0,3)]; r=[]
    for s in S:
        vals={y:F(rng.randrange(-6,7),3) for y in product((0,1),repeat=2)}
        v=[vals[tuple(x[i] for i in s)] for x in xs]; m=sum(z*y for z,y in zip(w,v));r.append([y-m for y in v])
    def dot(a,b):return sum(z*x*y for z,x,y in zip(w,a,b))
    for i,j in combinations(range(4),2):
        if not set(S[i])&set(S[j]):check(dot(r[i],r[j])==0)
    a=[F(rng.randrange(-5,6),3) for s in S]; y=[sum(a[i]*r[i][j] for i in range(4)) for j in range(len(xs))]
    check(dot(y,y)<=3*sum(a[i]**2*dot(v,v) for i,v in enumerate(r)))
print(f'{checks} exact assertions PASS')
