"""Exact finite controls for TG150, not continuous Wilson integration."""
from fractions import Fraction as F
from itertools import product
from random import Random
from collections import defaultdict

checks = 0
def check(ok):
    global checks
    assert ok
    checks += 1

def mul(a,b):
    w,x,y,z=a; t,i,j,k=b
    return (w*t-x*i-y*j-z*k,w*i+x*t+y*k-z*j,w*j-x*k+y*t+z*i,w*k+x*j-y*i+z*t)
def inv(a): return (a[0],-a[1],-a[2],-a[3])
def word(*xs):
    v=(1,0,0,0)
    for x in xs: v=mul(v,x)
    return v
def energy(*xs): return 1-word(*xs)[0]
Q=tuple(tuple(s if j==i else 0 for j in range(4)) for i in range(4) for s in (-1,1))
# 2 adjacent squares: bottom 0,1; top 2,3; vertical 4,5,6.
edges=((0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5))
faces=(((0,1),(5,1),(2,-1),(4,-1)),((1,1),(6,1),(3,-1),(5,-1)))
face_edges=[{e for e,s in f} for f in faces]
N=8; X,Z,Y=2,3,4

def sp(U,t,f): return energy(*(U[t][e] if s==1 else inv(U[t][e]) for e,s in faces[f]))
def tp(U,T,t,e):
    a,b=edges[e]; u=(t+1)%N
    return energy(U[t][e],T[t][b],inv(U[u][e]),inv(T[t][a]))
def align(U,T,e):
    a,b=edges[e]
    return word(inv(T[X][a]),U[X][e],T[X][b]),word(T[Z][a],U[Y][e],inv(T[Z][b]))
def switch(U,T,I):
    V=[list(row) for row in U]
    for e in I:
        a,b=edges[e]; x,y=align(U,T,e)
        V[X][e]=word(T[X][a],y,inv(T[X][b]))
        V[Y][e]=word(inv(T[Z][a]),x,T[Z][b])
    return V
def action(U,T): return sum(sp(U,t,f) for t in range(N) for f in range(2))+sum(tp(U,T,t,e) for t in range(N) for e in range(7))
def mark(U,t,fs): return tuple(1-sp(U,t,f) for f in fs)

def checks_local(U,T,I,fs):
    V=switch(U,T,I); check(switch(V,T,I)==U)
    check(mark(V,X,fs)==mark(U,Y,fs) and mark(V,Y,fs)==mark(U,X,fs))
    for e in range(7):
        check(tp(U,T,X,e)+tp(U,T,Z,e)==tp(V,T,X,e)+tp(V,T,Z,e))
    for f,A in enumerate(face_edges):
        if A<=I or not A&I:
            check(sp(U,X,f)+sp(U,Y,f)==sp(V,X,f)+sp(V,Y,f))
    old=sum(sp(U,t,f) for t in (X,Y) for f,A in enumerate(face_edges) if A&I and not A<=I)+sum(tp(U,T,t,e) for t in (X-1,Y) for e in I)
    middle=sum(tp(U,T,t,e) for t in (X,Z) for e in I)
    d=action(V,T)-action(U,T)
    # Bound uses incidence at most 5 per changed link per slice in 3D.
    check(abs(d)<=3*old+160*middle)
    return V,d

rng=Random(150)
for k in range(24):
    U=[[rng.choice(Q) for e in edges] for t in range(N)]
    T=[[rng.choice(Q) for a in range(6)] for t in range(N)]
    for fs in ((0,),(1,),(0,1)):
        I=set().union(*(face_edges[f] for f in fs))
        checks_local(U,T,I,fs)
        # Fixed full orientation orbit; hidden orientation changes are retained.
        rows={}
        for bits in product((0,1),repeat=7):
            W=switch(U,T,{e for e,b in enumerate(bits) if b})
            x,y=mark(W,X,fs),mark(W,Y,fs)
            p=F(1,2**action(W,T))
            rows[bits]=(x,y,p)
        total=sum(p for x,y,p in rows.values())
        A=defaultdict(F); B=defaultdict(F); G=defaultdict(F); full=F(0); raw=F(0)
        for bits,(x,y,p) in rows.items():
            local=tuple(b^(e in I) for e,b in enumerate(bits))
            glob=tuple(1-b for b in bits)
            q=rows[local][2]; qg=rows[glob][2]
            check(rows[local][:2]==(y,x))
            m=(p+q)/2; tau=(p-q)/(p+q); v=F(sum(x)-sum(y),2)
            A[x,y]+=p; B[x,y]+=q; G[x,y]+=qg
            full+=m*v*v*tau*tau/total; raw+=m*v*v/total
        check(B==G)
        budget=F(0); loss=F(0)
        for bits,(x,y,p) in rows.items():
            local=tuple(b^(e in I) for e,b in enumerate(bits)); q=rows[local][2]
            v=F(sum(x)-sum(y),2); m=(p+q)/2; tau=(p-q)/(p+q)
            t=(A[x,y]-B[x,y])/(A[x,y]+B[x,y]); loss+=m*v*v*(tau-t)**2/total
        for (x,y),p in A.items():
            q=B[x,y]; v=F(sum(x)-sum(y),2); budget+=v*v*(p-q)**2/(2*(p+q)*total)
        check(full-budget==loss and 0<=budget<=full<=raw)
        if raw: check(budget<raw)
# Exact elementary inequality sech^2(log(p/q)/2)>=exp(-abs(log(p/q))).
for p,q in product(range(1,41),repeat=2):
    check(F(4*p*q,(p+q)**2)>=F(min(p,q),max(p,q)))
print(f'{checks} exact rational/group assertions PASS')
