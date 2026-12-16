#!/usr/bin/env python3
"""Exact finite periodic bridge, signed polarization and selected defect replay.
Johl Brown/DASHI, ChatGPT-assisted. Not a continuous Wilson mass-gap test.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
rng = Random(408)
checks = 0

def ck(a,b):
    global checks
    assert a == b, (a,b)
    checks += 1

def mm(A,B):
    return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]

def power(A,k):
    out = [[F(i==j) for j in range(len(A))] for i in range(len(A))]
    for _ in range(k):
        out=mm(out,A)
    return out

def stats(row,f,g):
    m=sum(row)
    a=sum(w*u for w,u in zip(row,f))/m
    b=sum(w*v for w,v in zip(row,g))/m
    cov=sum(w*(u-a)*(v-b) for w,u,v in zip(row,f,g))/m
    return a,b,cov

for _ in range(100):
    n=rng.randint(2,4); I=range(n)
    V=[[F(rng.randint(1,6)) for j in I] for i in I]
    K=mm(V,list(map(list,zip(*V))))
    b=rng.randint(1,3); s=b+rng.randint(1,3)
    A,B,L,P=power(K,b),power(K,s-b),power(K,s),power(K,2*s)
    A2,B2,C=power(K,2*b),power(K,2*(s-b)),power(K,2*s-b)
    Z=sum(P[i][i] for i in I)
    f=[F(rng.randint(-5,5),rng.randint(1,4)) for i in I]
    g=[F(rng.randint(-5,5),rng.randint(1,4)) for i in I]
    pi=[[L[x][w]**2/Z for w in I] for x in I]
    ck(sum(map(sum,pi)),F(1))
    rows={(x,w):[A[x][y]*B[y][w] for y in I] for x,w in product(I,repeat=2)}
    H={(x,w):stats(row,f,g) for (x,w),row in rows.items()}
    for (x,w),row in rows.items(): ck(sum(row),L[x][w])
    J=[[sum(rows[x,w][y]*rows[x,w][z] for x,w in product(I,repeat=2))/Z for z in I] for y in I]
    ck(J,[[A2[y][z]*B2[z][y]/Z for z in I] for y in I])
    d=sum(J[y][z]*(f[y]-f[z])*(g[y]-g[z]) for y,z in product(I,repeat=2))/2
    loss=sum(pi[x][w]*H[x,w][2] for x,w in product(I,repeat=2))
    ck(d,loss)
    c0=sum(P[y][y]*f[y]*g[y] for y in I)/Z
    c2=sum(J[y][z]*f[y]*g[z] for y,z in product(I,repeat=2))
    ck(d,c0-c2)
    loss1=F(0);gamma=F(0);gamma_trace=F(0)
    for x in I:
        row=[A[x][y]*C[y][x] for y in I]
        u,v,cov=stats(row,f,g)
        loss1+=P[x][x]*cov/Z
        gamma+=sum(pi[x][w]*(H[x,w][0]-u)*(H[x,w][1]-v) for w in I)
        gamma_trace+=sum(A[x][y]*B2[y][z]*A[z][x]*(f[y]-u)*(g[z]-v) for y,z in product(I,repeat=2))/Z
        ck(sum(pi[x][w]*H[x,w][0] for w in I),P[x][x]*u/Z)
        ck(sum(pi[x][w]*H[x,w][1] for w in I),P[x][x]*v/Z)
    ck(gamma,gamma_trace);ck(loss1,d+gamma)
    # Reflection-compatible tilt, asymmetric conditional half weights allowed.
    W0={(x,w):F(rng.randint(1,5),5) for x,w in product(I,repeat=2)}
    Wp={(x,w,y):F(rng.randint(1,5),5) for x,w,y in product(I,repeat=3)}
    Wm={(x,w,y):F(rng.randint(1,5),5) for x,w,y in product(I,repeat=3)}
    mass=F(0); energy=F(0); sep_energy=F(0); direct=F(0); defect=F(0)
    for x,w in product(I,repeat=2):
        rp=[rows[x,w][y]*Wp[x,w,y] for y in I]
        rm=[rows[x,w][y]*Wm[x,w,y] for y in I]
        up,_,vp=stats(rp,f,f);um,_,vm=stats(rm,f,f)
        m=W0[x,w]*sum(rp)*sum(rm)/Z
        mass+=m;sep_energy+=m*(vp+vm+(up-um)**2)/2
        for y,z in product(I,repeat=2):
            p=rows[x,w][y]*rows[x,w][z]/Z
            wgt=W0[x,w]*Wp[x,w,y]*Wm[x,w,z]
            q=p*(f[y]-f[z])**2/2
            direct+=q;energy+=wgt*q;defect+=(1-wgt)*q
    ck(energy,sep_energy);ck(direct,energy+defect);ck(direct>=energy,True)
    ck(F(0)<mass<=1,True)
print(f'PASS {checks} exact rational assertions (two-boundary bridge, signed polarization, closing predictor, tilted half-path loss)')
