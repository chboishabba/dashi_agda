#!/usr/bin/env python3
"""Exact finite periodic calendar-loss comparisons; not a Wilson gap test.
Johl Brown/DASHI, ChatGPT-assisted.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
rng=Random(408)
checks=0

def ck(a,b):
    global checks
    assert a==b,(a,b)
    checks+=1

def mm(A,B):
    return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]

def powers(K,m):
    n=len(K); out=[[[F(i==j) for j in range(n)] for i in range(n)]]
    for _ in range(m): out.append(mm(out[-1],K))
    return out

def pairing(A,B,f,g):
    return sum(A[i][j]*B[j][i]*f[i]*g[j] for i,j in product(range(len(f)),repeat=2))

def loss(mu,f):
    return sum(sum(w*v*v for w,v in zip(r,f))-sum(w*v for w,v in zip(r,f))**2/sum(r) for r in mu if sum(r))

for _ in range(160):
    n=rng.randint(2,4); I=range(n)
    V=[[F(rng.randint(1,6)) for j in I] for i in I]
    K=mm(V,list(map(list,zip(*V))))
    b=rng.randint(1,4); M=2*b+rng.randint(1,3*b+1)
    P=powers(K,M); Z=sum(P[M][i][i] for i in I)
    pi=[P[M][i][i]/Z for i in I]
    mu=[[P[b][i][j]*P[M-b][j][i]/Z for j in I] for i in I]
    Q=[[mu[i][j]/pi[i] for j in I] for i in I]
    c=min(F(1),F(M-2*b,b))
    f=[F(rng.randint(-9,9),rng.randint(1,4)) for i in I]
    # All tested forms are on the same original normalized trace.
    C=[pairing(P[t],P[M-t],f,f)/Z for t in range(M+1)]
    d1=C[0]-C[b]; d2=C[0]-C[2*b]
    L=loss(mu,f); qf=[sum(w*v for w,v in zip(r,f)) for r in Q]
    drift=sum(w*(u-v)**2 for w,u,v in zip(pi,f,qf))
    ck(2*d1,L+drift)
    ck(d2>=c*d1,True); ck(d2>=c*L/2,True)
    ck(L>=d2,True)
    gamma=L-d2
    ck(gamma>=0,True);ck(gamma<=(1-c/2)*L,True)
    for t in range(M//2): ck(C[t]>=C[t+1],True)
    for t in range(1,M): ck(C[t-1]-2*C[t]+C[t+1]>=0,True)
    if M>=3*b:
        ck(d2,L/2+drift/2+C[b]-C[2*b]);ck(gamma<=L/2,True)
    # Arbitrary original positive selected-factor likelihood, represented on the pair.
    tilted=[[mu[i][j]*F(rng.randint(1,5),5) for j in I] for i in I]
    z=sum(map(sum,tilted)); norm=[[w/z for w in r] for r in tilted]
    ck(L>=z*loss(norm,f),True);ck(d2>=c*z*loss(norm,f)/2,True)
    # Polarization keeps signed cross-entries; order is quadratic, not entrywise.
    g=[F(rng.randint(-9,9),rng.randint(1,4)) for i in I]
    h=[x+y for x,y in zip(f,g)]
    def cross_loss(f,g):
        return sum(sum(w*u*v for w,u,v in zip(r,f,g))-sum(w*u for w,u in zip(r,f))*sum(w*v for w,v in zip(r,g))/sum(r) for r in mu)
    ck(loss(mu,h),L+loss(mu,g)+2*cross_loss(f,g))
    D=lambda f,g: (pairing(P[0],P[M],f,g)-pairing(P[2*b],P[M-2*b],f,g))/Z
    ck(D(h,h),D(f,f)+D(g,g)+2*D(f,g))

# Whole padded, reflection-even marked block: positive traces on nonoverlap.
for _ in range(100):
    n=3; I=range(n)
    V=[[F(rng.randint(1,5)) for j in I] for i in I]
    K=mm(V,list(map(list,zip(*V))))
    w=rng.randint(1,3); b=w+rng.randint(0,3); M=3*b+rng.randint(0,3)
    P=powers(K,M); Z=sum(P[M][i][i] for i in I)
    # Reflection-even conditional observable of a complete w-step path, here endpoint function.
    marks=[[F(rng.randint(-5,5)) for j in I] for i in I]
    marks=[[marks[i][j]+marks[j][i] for j in I] for i in I]
    H=[[P[w][i][j]*marks[i][j] for j in I] for i in I]
    def C(t):
        A=mm(mm(mm(H,P[t-w]),H),P[M-t-w])
        return sum(A[i][i] for i in I)/Z
    ck(C(b)>=C(2*b),True)
    states=list(product(I,repeat=2)); n2=len(states)
    joint=[[P[w][i][j]*P[b-w][j][k]*P[w][k][l]*P[M-b-w][l][i]/Z for k,l in states] for i,j in states]
    f=[marks[i][j] for i,j in states]; pi=[sum(r) for r in joint]
    ck(sum(pi),F(1));ck(pairing(joint,[[F(1) for j in range(n2)] for i in range(n2)],f,f),C(b))
    c0=sum(p*v*v for p,v in zip(pi,f)); L=loss(joint,f)
    ck(c0-C(2*b)>=L/2,True)

# The half constant is sharp on the full M>=3b calendar, even for positive PSD K.
for k in (10,100,1000,10000):
    lam=F(k-1,k); b=1; M=3
    cb=(lam+lam**2)/(1+lam**3)
    ratio=(1-cb)/(1-cb**2)
    ck(ratio>F(1,2),True);ck(ratio<F(1,2)+F(1,k),True)
print(f'PASS {checks} exact rational assertions (periodic calendar, positive trace, selected loss, signed polarization, padded even words, sharpness)')
