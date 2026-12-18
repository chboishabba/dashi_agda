#!/usr/bin/env python3
"""Exact selected D4 SU2 full compact quartic response, using ST3.
The input phase chart is fixed; no global Wilson or gap claim.
"""
import sympy as S
from itertools import combinations,product
from math import comb
Q=S.Rational
edges=[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2]
B=S.zeros(24,8)
for k,(i,j) in enumerate(edges): B[k,i]=1; B[k,j]=-1
Br=B[:,1:]; Li=(Br.T*Br).inv(); P=S.eye(24)-Br*Li*Br.T
K=(B.T*B+S.ones(8)/8).inv()-S.ones(8)/8
W=S.Matrix(24,24,lambda a,b: K[edges[a][0],edges[b][0]]*K[edges[a][1],edges[b][1]]-K[edges[a][0],edges[b][1]]*K[edges[a][1],edges[b][0]])
axes=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
base=[]
for v,n in zip(range(2,6),axes):
    a=S.zeros(24,3); a[edges.index((0,v)),:]=S.Matrix([n]);base.append(a)
cache={}; checks=0
for c in product((1,-1,0),repeat=4):
    a=sum((v*k for v,k in zip(base,c)),S.zeros(24,3))
    y=S.zeros(1,3).col_join(-Li*Br.T*a); a0=a+B*y
    assert Br.T*a0==S.zeros(7,3); checks+=1
    assert all(i==0 or a[e,:]==S.zeros(1,3) for e,(i,j) in enumerate(edges)); checks+=1
    quantum=(Q(7,32)*(a0.T*a0).trace()+(a0.T*W*a0).trace())/3
    # Negative quartic action coefficient from two exponential factors.
    # All three factors cannot be nontrivial: h_0=1 on selected edges,
    # and V=1 on every other edge. Colour vectors omit /sqrt(3).
    quartic=0
    for e,(i,j) in enumerate(edges):
        u=a[e,:] if i==0 else y[i,:]; v=-y[j,:]
        aa=u.dot(u)/3; bb=v.dot(v)/3; uv=u.dot(v)/3
        quartic+=(aa*aa+bb*bb)/24+aa*bb/4+uv*(aa+bb)/6
    cache[c]=(quantum,quartic,(a0.T*a0).trace()/6)
r,s,x=S.symbols('r s x',positive=True)
Z=[0,0]; C=[0,0]; D=[0,0]; E={}; phase=(1,-1,0)
for g in product(range(3),repeat=4):
    if g[0]!=0: continue
    a,b,c,d=g; nr=int(a==b)+int(c==d); ns=sum(int(i==j) for i in (a,b) for j in (c,d)); i=int((c+d-a-b)%3!=0)
    weight=r**nr*s**ns
    coeff=[sum(cache[tuple(phase[(rr+z)%3] for z in g)][k] for rr in range(3)) for k in range(3)]
    Z[i]+=weight; C[i]+=coeff[0]*weight; D[i]+=coeff[1]*weight
    # leading energy differences exactly reproduce CF5 weights.
    off=coeff[2]-Q(nr,8)-Q(7*ns,48)
    # actual E2 increases with equality, so subtract the positive terms.
    E[g]=off
assert len(set(E.values()))==1; checks+=1
assert S.expand(Z[0]-(r*r*s**4+4*r+4*s*s))==0; checks+=1
assert S.expand(Z[1]-2*(r*r+4*r*s*s+4*s))==0; checks+=1
assert S.expand(576*C[0]-(943*r*r*s**4+2985*r+3155*s*s))==0
assert S.expand(576*C[1]-(1567*r*r+6608*r*s*s+5991*s))==0
assert S.expand(2985984*D[0]-(522044*r*r*s**4+1600831*r+2089239*s*s))==0
assert S.expand(2985984*D[1]-(964116*r*r+4136854*r*s*s+3362669*s))==0
checks+=4
for name,M in [('quantum',C),('full classical',D)]:
    num=S.factor(M[0]*Z[1]-M[1]*Z[0]); print(name,'M0',S.factor(M[0]),'M1',S.factor(M[1]),'num',num)
    p=S.factor(num.subs({r:x**6,s:x**7}))
    divisor=x**13*(x-1) if name=='quantum' else -x**13
    h=S.Poly(S.cancel(p/divisor),x); n=h.degree()
    bern=[sum(h.nth(i)*Q(comb(j,i),comb(n,i)) for i in range(j+1)) for j in range(n+1)]
    assert all(v>0 for v in bern); checks+=len(bern)
    print('positive Bernstein coefficients',len(bern),'minimum',min(bern))
print('PASS',checks,'exact rational assertions')
