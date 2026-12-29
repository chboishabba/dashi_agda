#!/usr/bin/env python3
"""Actual selected SU2 D4 compact-star trial-restoration coefficient.
Exact rational graph/Lie algebra; no continuum Wilson gap claim.
"""
import sympy as S
from itertools import combinations,product
from collections import defaultdict
from math import comb
Q=S.Rational
edges=[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2]
B=S.zeros(24,8)
for k,(i,j) in enumerate(edges): B[k,i]=1; B[k,j]=-1
Br=B[:,1:]; L=Br.T*Br; Li=L.inv(); K=(B.T*B+S.ones(8)/8).inv()-S.ones(8)/8
P=S.eye(24)-Br*Li*Br.T; G=S.eye(24)-P
W=S.Matrix(24,24,lambda a,b: K[edges[a][0],edges[b][0]]*K[edges[a][1],edges[b][1]]-K[edges[a][0],edges[b][1]]*K[edges[a][1],edges[b][0]])
# tetrahedral colour vectors are integer vectors / sqrt(3). First-order
# vectors below omit /sqrt(3); cross products omit /3.
axes=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
base=[]
for v,n in zip(range(2,6),axes):
    a=S.zeros(24,3); a[edges.index((0,v)),:]=S.Matrix([n]);base.append(a)
# Actual selected chart; fixed tree T={0b:2<=b<=7} union {12}.
# At first order h_i=V_0i and h_1=h_2; root h0=0. Reopen tree coordinates.
def tree(a):
    h=S.zeros(8,3)
    for i in range(2,8): h[i,:]=a[edges.index((0,i)),:]
    h[1,:]=h[2,:]-a[edges.index((1,2)),:]
    u=a+B*h
    assert all(u[edges.index((0,i)),:]==S.zeros(1,3) for i in range(2,8))
    assert u[edges.index((1,2)),:]==S.zeros(1,3)
    return u
U=[tree(a) for a in base]
# compute only 3^4 possible replica amplitude rows once
cache={}; checks=0
for c in product((1,-1,0),repeat=4):
    a=sum((v*k for v,k in zip(U,c)),S.zeros(24,3)); a0=P*a
    x=S.zeros(1,3).col_join(-Li*Br.T*a)
    # ST5 SU2: Cstar=7/32 * sum |a0|^2 + a0^T W a0 in quaternion units
    quantum=(Q(7,32)*(a0.T*a0).trace()+(a0.T*W*a0).trace())/3
    b=S.zeros(24,3)
    for e,(i,j) in enumerate(edges):
        v=x[i,:].cross(a[e,:])-x[i,:].cross(x[j,:])-a[e,:].cross(x[j,:]); b[e,:]=v
    # P_grad b, Frobenius norm squared/(2N)=quaternion norm squared/2
    classical=((G*b).T*(G*b)).trace()/18
    assert quantum>=0 and classical>=0; checks+=2
    cache[c]=(quantum,classical)
phase=(1,-1,0)
rows=defaultdict(lambda:[0,Q(0),Q(0)])
for g in product(range(3),repeat=4):
    if g[0]!=0: continue
    a,b,c,d=g
    # edges 12,34 within pairs; 13,14,23,24 cross pair
    nr=int(a==b)+int(c==d); ns=sum(int(i==j) for i in (a,b) for j in (c,d)); collective=(c+d-a-b)%3
    coeff=[sum(cache[tuple(phase[(rr+z)%3] for z in g)][i] for rr in range(3)) for i in (0,1)]
    key=(collective==0,nr,ns); row=rows[key]; row[0]+=1; row[1]+=coeff[0]; row[2]+=coeff[1]
r,s=S.symbols('r s',positive=True)
Z=[0,0]; C=[0,0]; D=[0,0]
for (zero,nr,ns),(n,c,d) in sorted(rows.items()):
    i=0 if zero else 1; w=r**nr*s**ns; Z[i]+=n*w; C[i]+=c*w; D[i]+=d*w
    print('class',zero,nr,ns,n,c,d)
assert S.expand(Z[0]-(r*r*s**4+4*r+4*s*s))==0; checks+=1
assert S.expand(Z[1]-2*(r*r+4*r*s*s+4*s))==0; checks+=1
assert S.expand(576*C[0]-(943*r*r*s**4+2985*r+3155*s*s))==0
assert S.expand(576*C[1]-(1567*r*r+6608*r*s*s+5991*s))==0
assert S.expand(324*D[0]-(279*r*r*s**4+286*r+341*s*s))==0
assert S.expand(324*D[1]-(135*r*r+1034*r*s*s+643*s))==0
checks+=4
for name,M in [('quantum',C),('classical',D)]:
    # Cov(X, M)=3/2*(M0 Z1 - M1 Z0)/(Z0+Z1)^2, X=1 or -1/2.
    num=S.factor(M[0]*Z[1]-M[1]*Z[0]); print(name,'M0',S.factor(M[0]),'M1',S.factor(M[1]),'num',num)
    x=S.symbols('x'); p=S.factor(num.subs({r:x**6,s:x**7})); 
    h=S.Poly(S.cancel(p/(x**13*(x-1))),x); n=h.degree()
    bern=[sum(h.nth(i)*Q(comb(j,i),comb(n,i)) for i in range(j+1)) for j in range(n+1)]
    assert all(v>0 for v in bern); checks+=len(bern)
    print('positive Bernstein coefficients:',len(bern),'minimum:',min(bern))
print('PASS',checks,'exact rational assertions')
