#!/usr/bin/env python3
"""Original spatial-column centre quotient: exact finite orbit algebra.
No continuous Wilson equilibrium or continuum mass-gap claim.
"""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from math import comb
from random import Random
N = 0
def ck(value):
    global N
    assert value
    N += 1
# Literal oriented cube (spatial subgraph); Z2 orientations disappear.
vertices = tuple(product(range(2), repeat=3))
edges = [(x, i) for x in vertices for i in range(3) if x[i] == 0]
idx = {e:i for i,e in enumerate(edges)}
def shift(x,i):
    return tuple(v+int(j==i) for j,v in enumerate(x))
faces = []
for i,j in combinations(range(3),2):
    for x in vertices:
        if x[i]==x[j]==0:
            faces.append((idx[x,i],idx[shift(x,i),j],idx[shift(x,j),i],idx[x,j]))
flux = Counter(tuple((-1)**sum(z[e] for e in face) for face in faces)
               for z in product((0,1),repeat=len(edges)))
ck(len(edges)==12 and len(faces)==6)
ck(len(flux)==32 and set(flux.values())=={128})
ck(all(sum(x<0 for x in f)%2==0 for f in flux))
# The literal temporal plaquettes have two parallel spatial links in
# the same column; the column flip cancels. Spatial faces get coboundary.
for z in product((0,1),repeat=len(edges)):
    ck(all((-1)**(z[e]+z[e])==1 for e in range(len(edges))))
    ck(sum(sum(z[e] for e in face) for face in faces)%2==0)
# Finite orbit weights (integrated temporal trace sums represented by
# exact integers). These are algebra controls, not SU2 path samples.
rng = Random(369)
fs=list(flux)
def tv(p,q): return sum(abs(x-y) for x,y in zip(p,q))/2
def cov(p,x,y):
    return sum(a*b*c for a,b,c in zip(p,x,y))-sum(a*b for a,b in zip(p,x))*sum(a*c for a,c in zip(p,y))
for trial in range(48):
    M=4+2*(trial%4); R=F(2+trial%3); O=4
    # Two good, including a sign-transformed positive representative;
    # two arbitrary, potentially frustrated orbits.
    base=[tuple(rng.randrange(M//2,M+1) for _ in faces) for _ in range(2)]
    sign=rng.choice(fs); base[1]=tuple(x*y for x,y in zip(base[1],sign))
    base += [tuple(rng.randrange(-M,M+1) for _ in faces) for _ in range(2)]
    A=[[sum(t*f for t,f in zip(T,z)) for z in fs] for T in base]
    star=[max(a) for a in A]
    good=[s==sum(abs(t) for t in T) and min(abs(t) for t in T)>=M//2 for s,T in zip(star,base)]
    weights=[[R**(a-s) for a in aa] for s,aa in zip(star,A)]
    S=[sum(w) for w in weights]; Rsum=[x-1 for x in S]
    K=[F(1,x) for x in S]
    prior=[F(rng.randrange(1,10)) for _ in range(O)]
    raw=[w*R**a for w,a in zip(prior,star)]
    ref=[w/sum(raw) for w in raw]
    rawmu=[w*s for w,s in zip(raw,S)]; mu=[w/sum(rawmu) for w in rawmu]
    ck(sum(mu)==sum(ref)==1)
    ck(ref==[p*k/sum(p*k for p,k in zip(mu,K)) for p,k in zip(mu,K)])
    x=R**(-M); B=(1+x)**len(faces)-1
    for i in range(O):
        ck(S[i]>=1 and K[i]<=1)
        if good[i]:
            ck(A[i].count(star[i])==1)
            ck(Rsum[i]<=B)
            ck(sum(w for a,w in zip(A[i],weights[i]) if a!=star[i])/S[i]<=B)
            ck(all(a==star[i] or a<=star[i]-M for a in A[i]))
    bad=sum(p for p,g in zip(mu,good) if not g)
    loss=sum(p*(1-k) for p,k in zip(mu,K))
    ck(loss<=bad+B)
    ck(tv(mu,ref)<=loss/(1-loss))
    # Lift original and maximizer distributions on common raw orbit points.
    p=[mu[i]*w/S[i] for i in range(O) for w in weights[i]]
    q=[ref[i]*F(int(a==star[i]),A[i].count(star[i])) for i in range(O) for a in A[i]]
    ck(sum(p)==sum(q)==1)
    ck(tv(p,q)<=tv(mu,ref)+bad+B)
    vals=[F(rng.randrange(-12,13),3) for _ in p]
    scores=[F(a) for aa in A for a in aa]
    stars=[F(a) for a in star for _ in fs]
    cap=max(map(abs,vals)); Acap=M*len(faces)
    ck(abs(sum((pi-qi)*v for pi,qi,v in zip(p,q,vals)))<=2*cap*tv(p,q))
    ck(abs(cov(p,vals,scores)-cov(q,vals,stars))<=6*cap*Acap*tv(p,q))
    # Original-orbit signed response: replace score by orbit maximum.
    ck(abs(cov(p,vals,scores)-cov(p,vals,stars))<=4*cap*Acap*(bad+B))
# Polynomial bound, exact rational checks of surface combinatorics.
for n in range(1,33):
    for x in (F(1,16),F(1,64),F(1,256)):
        ck((1+x)**n-1==sum(comb(n,k)*x**k for k in range(1,n+1)))
        if n*x<=F(1,2): ck((1+x)**n-1<=2*n*x)
print(N, 'exact rational/integer assertions PASS')
