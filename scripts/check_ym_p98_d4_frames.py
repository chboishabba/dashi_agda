#!/usr/bin/env python3
"""Exact D4 root-star, spatial C3, triangle Hodge and E8 root-carrier checks.
No estimate on the Yang-Mills physical transfer or its mass gap.
"""
from itertools import combinations, product
from fractions import Fraction as F
import sympy as s

V=range(8)
E=[(i,j) for i,j in combinations(V,2) if i//2!=j//2]
idx={e:i for i,e in enumerate(E)}
D=s.zeros(24,8)
for k,(a,b) in enumerate(E):
    D[k,a]=1; D[k,b]=-1

def vertex(i):
    return tuple((-1)**(i%2) if k==i//2 else 0 for k in range(4))
roots={tuple(a+b for a,b in zip(vertex(i),vertex(j))) for i,j in E}
D4={tuple((p if k==i else q if k==j else 0) for k in range(4))
    for i,j in combinations(range(4),2) for p,q in product((-1,1),repeat=2)}
assert roots==D4 and len(roots)==24
# Pair matching partitions on axes 0=time, 1,2,3=space.
matchings=[{(0,1),(2,3)},{(0,2),(1,3)},{(0,3),(1,2)}]
frames=[[k for k,(i,j) in enumerate(E) if (i//2,j//2) in m] for m in matchings]
assert [len(f) for f in frames]==[8,8,8]
assert sorted(sum(frames,[]))==list(range(24))
# Actual spatial cyclic action, retaining oriented edge signs.
perm=[0,2,3,1]
vperm=lambda v: 2*perm[v//2]+v%2
S=s.zeros(24); U=s.zeros(8)
for k,(a,b) in enumerate(E):
    i,j=vperm(a),vperm(b)
    S[idx[tuple(sorted((i,j)))],k]=1 if i<j else -1
for v in V:U[vperm(v),v]=1
assert S**3==s.eye(24) and S*D==D*U
for i in range(3):
    assert {k for k in range(24) for j in frames[i] if S[k,j]}==set(frames[(i+1)%3])
P=s.eye(24)-D*(D.T*D).pinv()*D.T
assert P.rank()==17 and S*P==P*S
P0=(s.eye(24)+S+S**2)/3
assert (P0*P).rank()==5
# Frame-private cycle spaces: two squares per family.
C=s.zeros(24,6)
for j,m in enumerate(matchings):
    for k,(a,b) in enumerate(sorted(m)):
        path=[2*a,2*b,2*a+1,2*b+1,2*a]
        for i,l in zip(path,path[1:]):
            C[idx[tuple(sorted((i,l)))],2*j+k]+=1 if i<l else -1
assert D.T*C==s.zeros(8,6) and C.T*C==4*s.eye(6)
Pi=C*C.T/4
Pm=P-Pi
assert Pi.rank()==6 and Pm.rank()==11 and Pm**2==Pm
assert Pi*S==S*Pi and (P0*Pi).rank()==2 and (P0*Pm).rank()==3
# All 32 triangles use exactly one edge from each matching.
T=[v for v in combinations(V,3) if len({x//2 for x in v})==3]
B=s.zeros(24,len(T))
for k,(a,b,c) in enumerate(T):
    es=[((a,b),1),((b,c),1),((a,c),-1)]
    assert {i for i,f in enumerate(frames) if any(idx[e] in f for e,_ in es)}=={0,1,2}
    for e,sign in es:B[idx[e],k]=sign
assert len(T)==32 and D.T*B==s.zeros(8,32)
assert B.rank()==17
H=B*B.T
assert H.eigenvals()=={0:7,4:6,6:8,8:3}
assert P*H==H and H*P==H
assert all(sum(abs(B[i,j]) for j in range(32))==4 for i in range(24))
# D4+D4 root carrier inside ordinary E8 coordinates.
E8={tuple(F(p if k==i else q if k==j else 0) for k in range(8))
    for i,j in combinations(range(8),2) for p,q in product((-1,1),repeat=2)}
E8|={tuple(F(p,2) for p in signs) for signs in product((-1,1),repeat=8) if signs.count(-1)%2==0}
assert len(E8)==240
parts=[[],[],[],[],[]]
for v in E8:
    if all(x==0 for x in v[4:]):parts[0].append(v)
    elif all(x==0 for x in v[:4]):parts[1].append(v)
    elif all(x.denominator==1 for x in v):parts[2].append(v)
    else:parts[3+sum(x<0 for x in v[:4])%2].append(v)
assert [len(p) for p in parts]==[24,24,64,64,64]
print('PASS: 24 D4 roots; C3 cycle grades (5,6,6); private (2,2,2); mixed (3,4,4); triangle Hodge 0^7,4^6,6^8,8^3; E8 24+24+64+64+64')
