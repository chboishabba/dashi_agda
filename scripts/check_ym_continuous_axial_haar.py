#!/usr/bin/env python3
"""Exact continuous SU(2) Haar enclosures on the original L=2 axial chart.
Arbitrary frozen complement, fixed coarse pair, not the nonlinear printed-Q source.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import factorial, ceil
from time import monotonic

I = (1,0,0,0)
Q = tuple(tuple(s if i == j else 0 for i in range(4)) for s in (1,-1) for j in range(4))
Z = (0,0,0,0)
ONE = {Z:1}

def qmul(a,b):
    p,u,v,w=a; q,j,k,l=b
    return (p*q-u*j-v*k-w*l,p*j+u*q+v*l-w*k,p*k-u*l+v*q+w*j,p*l+u*k-v*j+w*q)

def qinv(a): return (a[0],-a[1],-a[2],-a[3])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def lin(a): return {tuple(int(i==j) for i in range(4)):v for j,v in enumerate(a) if v}
def add(a,b):
    c=a.copy()
    for k,v in b.items(): c[k]=c.get(k,0)+v
    return {k:v for k,v in c.items() if v}
def scale(a,c): return {k:v*c for k,v in a.items() if v*c}
def mul(a,b):
    c={}
    for k,v in a.items():
        for l,w in b.items():
            e=tuple(x+y for x,y in zip(k,l)); c[e]=c.get(e,0)+v*w
    return {k:v for k,v in c.items() if v}
def powers(a,n):
    p=[ONE]
    for _ in range(n): p.append(mul(p[-1],a))
    return p

@lru_cache(None)
def haar(k):
    if any(v%2 for v in k): return F(0)
    h=tuple(v//2 for v in k); m=sum(h)
    return F(prod(factorial(2*v)//factorial(v) for v in h),4**m*factorial(m+1))

def prod(xs):
    p=1
    for x in xs:p*=x
    return p

def integral(p): return sum((v*haar(k) for k,v in p.items()),F(0))

def step(z,i,S,d=1): return tuple((v+d*(j==i))%S for j,v in enumerate(z))
def face(z,i,j,S):return ((z,i),(step(z,i,S),j),(step(z,j,S),i),(z,j))
def incident(e,S):
    z,i=e
    for j in range(4):
        if i!=j:
            lo,hi=sorted((i,j));yield face(z,lo,hi,S);yield face(step(z,j,S,-1),lo,hi,S)

def literal(a,c,x,y,complement=None):
    z=(0,)*4;S=4;p=((z,0),(step(z,0,S),0));q=((z,1),(step(z,1,S),1))
    active=p+q; U=dict(complement or {}); U.update(zip(p,(qmul(a,qinv(x)),x)));U.update(zip(q,(qmul(c,qinv(y)),y)))
    faces=set().union(*(set(incident(e,S)) for e in active))
    def tr(f):
        a,b,c,d=(U.get(e,I) for e in f)
        return qmul(qmul(a,b),qmul(qinv(c),qinv(d)))[0]
    assert len(faces)==23
    return sum(map(tr,faces)),tr(face(z,0,1,S)),tr(face(step(z,0,S),0,1,S))

def vectors(a,c):
    A=tuple(6*i+5*j for i,j in zip(I,a)); B=tuple(6*i+5*j for i,j in zip(I,c))
    R=qmul(qinv(c),a)
    O=tuple(qmul(e,R) for e in (Q[:4]))
    return A,B,O

def actual_vectors(a,c,complement):
    # The shared origin face is the only face containing two active links.
    # Every other affected face is linear in one tail, including the adjacent mark.
    z=(0,)*4;S=4;p=((z,0),(step(z,0,S),0));q=((z,1),(step(z,1,S),1))
    active=p+q; faces=set().union(*(set(incident(e,S)) for e in active))
    F0=face(z,0,1,S);G0=face(step(z,0,S),0,1,S)
    left=[f for f in faces if set(f).intersection(p) and f!=F0]
    right=[f for f in faces if set(f).intersection(q) and f!=F0]
    assert len(left)==len(right)==11 and len(faces)==23
    assert all(len(set(f).intersection(active))==1 for f in left+right)
    assert G0 in left and len(set(F0).intersection(active))==2
    def tr(f,x,y):
        U=dict(complement);U.update(zip(p,(qmul(a,qinv(x)),x)));U.update(zip(q,(qmul(c,qinv(y)),y)))
        l,m,n,o=(U.get(e,I) for e in f)
        return qmul(qmul(l,m),qmul(qinv(n),qinv(o)))[0]
    basis=Q[:4]
    A=tuple(sum(tr(f,x,I) for f in left) for x in basis)
    B=tuple(sum(tr(f,I,y) for f in right) for y in basis)
    O=tuple(tuple(tr(F0,x,y) for x in basis) for y in basis)
    g=tuple(tr(G0,x,I) for x in basis)
    assert all(dot(O[i],O[j])==int(i==j) for i,j in product(range(4),repeat=2))
    assert dot(g,g)==1 and dot(A,A)<=121 and dot(B,B)<=121
    return A,B,O,g

def coefficients(a,c,n):
    A,B,O=vectors(a,c)
    return coefficients_from_vectors(A,B,O,I,n)

def coefficients_from_vectors(A,B,O,g,n):
    # z=Oy, v=A+z. On S^3, z.z=1.
    Az=lin(tuple(dot(A,o) for o in O)); z0=lin(tuple(dot(g,o) for o in O))
    norm=add({Z:dot(A,A)+1},scale(Az,2)); vz=add(Az,ONE); v0=add({Z:dot(A,g)},z0)
    N=powers(norm,(n+2)//2); Y=powers(lin(B),n)
    # Exact beta coefficients from derivatives of the x Haar exponential.
    # rows: 1,F,G,FG; y exponential is multiplied afterwards.
    rows=[[{} for _ in range(n+1)] for _ in range(4)]
    for m in range((n+2)//2+1):
        den=4**m*factorial(m)*factorial(m+1)
        if 2*m<=n: rows[0][2*m]=scale(N[m],F(1,den))
        if m and 2*m-1<=n:
            rows[1][2*m-1]=scale(mul(N[m-1],vz),F(2*m,den))
            rows[2][2*m-1]=scale(mul(N[m-1],v0),F(2*m,den))
        if m and 2*m-2<=n:
            p=scale(mul(N[m-1],z0),2*m)
            if m>1:p=add(p,scale(mul(mul(N[m-2],vz),v0),4*m*(m-1)))
            rows[3][2*m-2]=scale(p,F(1,den))
    out=[]
    for row in rows:
        out.append([sum((integral(mul(row[j],Y[k-j]))/factorial(k-j) for j in range(k+1) if row[j]),F(0)) for k in range(n+1)])
    return out

def masses(rows,beta):
    n=len(rows[0])-1;t=23*abs(beta)
    # e^t <= 4^ceil(t), using e<4; Taylor remainder is uniform for all marks.
    err=4**ceil(t)*t**(n+1)/factorial(n+1)
    mid=[sum((v*beta**k for k,v in enumerate(row)),F(0)) for row in rows]
    return [(v-err,v+err) for v in mid]

def imul(a,b):
    p=[x*y for x,y in product(a,b)];return min(p),max(p)
def isub(a,b):return a[0]-b[1],a[1]-b[0]
def idiv(a,b):
    assert b[0]>0
    return imul(a,(1/b[1],1/b[0]))

def covariance(box):
    z,f,g,fg=box
    return idiv(isub(imul(z,fg),imul(f,g)),imul(z,z))

def main():
    started=monotonic(); count=0; results=[]
    # Check original plaquette formula using rational non-axis unit quaternions too.
    pts=Q+((F(1,2),)*4,(F(3,5),F(4,5),0,0))
    for a,c in product(Q,repeat=2):
        A,B,O=vectors(a,c)
        for x,y in product(pts,repeat=2):
            z=tuple(sum(y[j]*O[j][i] for j in range(4)) for i in range(4))
            f=dot(x,z); assert literal(a,c,x,y)==(dot(A,x)+dot(B,y)+f,f,x[0]); count+=1
    # Four independent coarse chart representatives. No assertion about other pairs' integrals.
    for a,c in ((I,I),(Q[1],I),(Q[1],Q[2]),(Q[4],I)):
        rows=coefficients(a,c,18)
        assert [r[0] for r in rows]==[1,0,0,0];count+=4
        for beta in (F(1,16),F(1,8)):
            box=masses(rows,beta); assert box[0][0]>0
            cv=covariance(box); assert cv[0]<=cv[1];count+=2
            results.append((a,c,str(beta),str(box[0][0]),str(box[0][1]),str(cv[0]),str(cv[1])))
            print('coarse',a,c,'beta',beta,'Z',tuple(float(v) for v in box[0]),'Cov',tuple(float(v) for v in cv),flush=True)
    # General fixed complements: all spectator links on affected faces assigned
    # independently from a rational noncommuting unit quaternion alphabet.
    from random import Random
    rng=Random(369);z=(0,)*4;S=4
    active=((z,0),(step(z,0,S),0),(z,1),(step(z,1,S),1))
    faces=set().union(*(set(incident(e,S)) for e in active))
    spectators=sorted(set().union(*(set(f) for f in faces))-set(active))
    for case in range(8):
        complement={e:rng.choice(pts) for e in spectators}
        a,c=rng.choice(pts),rng.choice(pts)
        A,B,O,g=actual_vectors(a,c,complement)
        for x,y in product(pts,repeat=2):
            v=tuple(sum(y[j]*O[j][i] for j in range(4)) for i in range(4))
            f=dot(x,v); assert literal(a,c,x,y,complement)==(dot(A,x)+dot(B,y)+f,f,dot(g,x));count+=1
        rows=coefficients_from_vectors(A,B,O,g,12)
        assert [r[0] for r in rows]==[1,0,0,0];count+=4
        # Check linear response at zero independently from Haar E[xx^T]=I/4.
        assert rows[1][1]==F(1,4) and rows[2][1]==F(dot(A,g),4);count+=2
        box=masses(rows,F(1,16));cv=covariance(box);assert box[0][0]>0 and cv[0]<=cv[1];count+=2
        print('general complement',case,'Z',tuple(float(v) for v in box[0]),'Cov',tuple(float(v) for v in cv),flush=True)
    print('PASS',count,'exact source-formula and interval checks; seconds',monotonic()-started,flush=True)
    # Exact intervals are printed in deterministic machine-readable form.
    import json
    print(json.dumps(results),flush=True)

if __name__=='__main__':main()
