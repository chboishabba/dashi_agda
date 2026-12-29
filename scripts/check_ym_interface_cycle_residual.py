"""Finite Q8 exact interface tests; not continuous Wilson gap acceptance."""
from fractions import Fraction as Q
from itertools import product
from math import prod

# signed quaternion units: +1,+i,+j,+k,-1,-i,-j,-k
T=((0,1,2,3),(1,4,3,6),(2,7,4,1),(3,2,5,4))
def mul(a,b):
    return (T[a%4][b%4]+4*((a//4)^(b//4)))%8

def inv(a):
    return a if a%4==0 else (a+4)%8

def word(*xs):
    out=0
    for x in xs: out=mul(out,x)
    return out

raw=[9,3,3,3,1,3,3,3]
k=[Q(8*w,sum(raw)) for w in raw]
def edge(a,b,u,v): return k[word(a,v,inv(b),inv(u))]

def W(edges,A,B):
    n=1+max(max(e) for e in edges)
    return sum(prod(edge(a,b,h[u],h[v]) for (u,v),a,b in zip(edges,A,B))
               for h in product(range(8),repeat=n))/8**n

def conv(a,b):
    return [sum(a[x]*b[word(inv(x),g)] for x in range(8))/8 for g in range(8)]

chars=[[Q((-1)**((s*(g%4 in (1,3))+t*(g%4 in (2,3)))%2)) for g in range(8)]
       for s,t in product(range(2),repeat=2)] + [[Q(2 if g==0 else -2 if g==4 else 0) for g in range(8)]]
dims=[1,1,1,1,2]
lam=[sum(x*y for x,y in zip(k,c))/8/d for c,d in zip(chars,dims)]
checks=0
assert all(0<=x<=1 for x in lam) and lam[0]==1; checks+=1
for n in range(1,8):
    kn=k
    for _ in range(n-1): kn=conv(kn,k)
    for g in range(8):
        assert kn[g]==sum(d*l**n*c[g] for d,l,c in zip(dims,lam,chars)); checks+=1
    assert sum(kn)==8; checks+=1
    if n>=2:
        assert max(abs(x-1) for x in kn)<=sum(d*d*l*l for d,l in zip(dims[1:],lam[1:]))*max(lam[1:])**(n-2); checks+=1
for n in (2,3,4):
    E=[(i,i+1) for i in range(n-1)]
    for a,b in ((1,2),(3,4),(5,7)):
        assert W(E,[a]*(n-1),[b]*(n-1))==1; checks+=1
    E=E+[(n-1,0)]
    for a,b in ((0,0),(0,4),(1,2),(1,5),(4,4),(3,7)):
        val=W(E,[0]*(n-1)+[a],[0]*(n-1)+[b])
        assert val==sum(l**n*c[a]*c[b] for l,c in zip(lam,chars)); checks+=1
        assert val*val<=W(E,[0]*(n-1)+[a],[0]*(n-1)+[a])*W(E,[0]*(n-1)+[b],[0]*(n-1)+[b]); checks+=1
# Actual overlapping-cycle comparator: two loops share a tree edge.
E=[(0,1),(1,2),(2,0),(1,3),(3,0)]
A=[0]*5; B=[0]*5
assert W(E,A,B)!=W(E[:3],A[:3],B[:3])*W([(0,1),(1,2),(2,0)],A[:3],B[:3]); checks+=1
# Exact mixed cross-ratio on an actual small graph, including overlap.
E=[(0,1),(1,2),(2,0)]; A=[0,1,2]; B=[3,0,1]
for i,j in product(range(3),repeat=2):
    Ap=A.copy(); Bp=B.copy(); Ap[i]=4; Bp[j]=5
    vals=[Q(0)]*4
    for h in product(range(8),repeat=3):
        weights=[prod(edge(a,b,h[u],h[v]) for (u,v),a,b in zip(E,X,Y)) for X,Y in ((A,B),(Ap,B),(A,Bp),(Ap,Bp))]
        w,wa,wb,wab=weights; ra,rb=wa/w,wb/w; c=wab*w/(wa*wb)
        if i!=j: assert c==1
        vals[0]+=w; vals[1]+=w*ra; vals[2]+=w*rb; vals[3]+=w*ra*rb*c
    assert vals[3]*vals[0]/(vals[1]*vals[2])==W(E,Ap,Bp)*W(E,A,B)/(W(E,Ap,B)*W(E,A,Bp)); checks+=1
print(f"{checks} exact assertions PASS")
