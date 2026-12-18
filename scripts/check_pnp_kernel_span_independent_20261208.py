from itertools import product, combinations
from collections import Counter
import sympy as sp

def add(a,b,s=1): return tuple((x+s*y)%3 for x,y in zip(a,b))
def image(V,d):
    S={(0,)*d}
    for v in V: S={add(t,v,s) for t in S for s in (1,-1)}
    return S

def det(a,b,c):return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%3
P=[v for v in product(range(3),repeat=3) if next((x for x in v if x),0)==1]
A=set(product(range(3),repeat=3)); zero=(0,0,0)
classes=Counter(); saturated=set()
for V in combinations(P,6):
    S=image(V,3); c=sum(det(*t)==0 for t in combinations(V,3)); classes[len(S),c,zero in S]+=1
    if len(S)==27:saturated.add(frozenset(V))
assert classes=={(27,3,True):936,(25,5,True):468,(25,2,True):78,(26,4,False):234}
def canonical(v): return tuple(x*next(x for x in v if x)%3 for x in v)
orbit=set()
for u,v,w in product(P,repeat=3):
    if det(u,v,w)==0:continue
    for s,t in product((1,2),repeat=2):
        b=tuple(s*x%3 for x in v); c=tuple(t*x%3 for x in w)
        orbit.add(frozenset(map(canonical,(u,b,c,add(u,b),add(u,c),add(b,c)))))
assert orbit==saturated
checks=0
for n in (4,5,6):
    d=n-1; V=[tuple((int(i==u)-int(i==v))%3 for i in range(1,n)) for u,v in combinations(range(n),2)]
    A=set(product(range(3),repeat=d)); S={(0,)*d}; D=A-S
    for v in V:
        S={add(t,v,s) for t in S for s in (1,-1)}
        D={add(t,v) for t in D}&{add(t,v,-1) for t in D}
        assert D==A-S;checks+=1
    brute={tuple(sum(s*v[i] for s,v in zip(y,V))%3 for i in range(d)) for y in product((1,2),repeat=len(V))}
    assert brute==S
    assert len(S)==(26 if n==4 else 3**d)
    if n==4:
        assert D=={(0,)*d}
        for v in A-D:assert image(V+[v],d)==A;checks+=1
    print('K',n,'edges',len(V),'rank',sp.Matrix(V).rank(),'coverage',len(S),'holes',len(D))
print('six-direction classes',classes,'orbit',len(orbit),'reverse and extra-column checks',checks)
