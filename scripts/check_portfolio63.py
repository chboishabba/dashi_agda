from fractions import Fraction as F
from itertools import product, combinations, permutations
from collections import deque
from random import Random
import sympy as s
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ

# Literal cyclic 27 coordinates and cubic supports.
weights=[]
for b,i,j in product(range(3),repeat=3):
    w=[0]*9
    for k in range(3):
        w[3*b+k]=3*(i==k)-1
        w[3*((b+1)%3)+k]=1-3*(j==k)
    weights.append(tuple(w))
triples=[t for t in combinations(range(27),3) if all(sum(weights[i][k] for i in t)==0 for k in range(9))]
H=s.Matrix(27,len(triples),lambda i,j:int(i in triples[j]))
G=H*H.T
assert len(triples)==45 and H.rank()==21
assert G.eigenvals()=={15:1,6:20,0:6}
assert H.T*s.Matrix(weights)==s.zeros(45,9)
S=smith_normal_form(H,domain=ZZ)
factors=[abs(S[i,i]) for i in range(27) if S[i,i]]
print('cubic incidence:',len(triples),'rank',H.rank(),'Gram spectrum',G.eigenvals(),'Smith factors',factors)
# Carry distinguishability by a zero suffix.
D=lambda c:(c[0]+c[1],-c[0]+2*c[1])
def step(c,a=0,b=0):
    u,v=c[0]+a+b,c[1];d=(u+v+1)%3-1
    assert (2*(u-d)-v)%3==(u-d+v)%3==0
    return d,((2*(u-d)-v)//3,(u-d+v)//3)
C={(0,0)}; Q=deque(C)
while Q:
    c=Q.popleft()
    for a,b in product(range(-1,2),repeat=2):
        _,n=step(c,a,b)
        if n not in C:C.add(n);Q.append(n)
def word(c,n):
    out=[]
    for _ in range(n):d,c=step(c);out.append(d)
    return tuple(out)
for n in range(1,8):
    num=len({word(c,n) for c in C});print('zero suffix',n,num)
    if num==len(C):break
assert n==3
assert all(word(a,n)!=word(b,n) for a,b in combinations(C,2))
# NS strong concavity residual: exact clipped optimizer for discrete mass.
count=0
for h,q,f in product([F(i,4) for i in range(1,13)],[F(i,4) for i in range(13)],[F(i,8) for i in range(9)]):
    y=max(F(0),(1-q/h)/2)
    gap=h*y*(1-y)-q*y-(h*f*(1-f)-q*f)
    assert gap==h*(f-y)**2+(f-y)*(q-h*(1-2*y))
    assert gap>=h*(f-y)**2
    count+=1
print('allocation deficit checks',count)
# Exact projected matching reachability factorizes over usable SCCs.
def span(gs):
    S={0}
    for g in gs:S|={x^g for x in S}
    return S
def sums(A,B):return {a^b for a in A for b in B}
def reachable(labels,indices):
    out=set()
    for p in permutations(indices):
        if all((i,j) in labels for i,j in zip(indices,p)):
            r={0}
            for i,j in zip(indices,p):r=sums(r,labels[i,j])
            out|=r
    return out
rng=Random(63);checks=rankone=hybrid=0;quotient_checks=0
for n in range(1,7):
    for _ in range(100):
        labels={(i,j):set(rng.sample(range(8),rng.randrange(1,4))) for i,j in product(range(n),repeat=2) if i==j or rng.random()<.25}
        reach=[{i} for i in range(n)]
        for i,j in labels:reach[i].add(j)
        for k in range(n):
            for i in range(n):
                if k in reach[i]:reach[i]|=reach[k]
        comps=[];unused=set(range(n))
        while unused:
            i=min(unused);C0=sorted(j for j in unused if j in reach[i] and i in reach[j]);unused-=set(C0);comps.append(C0)
        actual=reachable(labels,list(range(n)));r={0};all_low=True;smallbase=0;directions=[];large=[]
        for C0 in comps:
            a=reachable(labels,C0);base=min(a);hull={base^x for x in span(y^base for y in a)}
            if len(hull)<=2:
                assert a==hull;smallbase^=base;directions.extend(x^base for x in hull)
            else:all_low=False;large.append(a)
            r=sums(r,a)
        assert r==actual
        U=span(directions)
        canonical=lambda x:min(x^u for u in U)
        q={canonical(smallbase)}
        for a in large:q={canonical(x^y) for x in q for y in a}
        assert {x^u for x in q for u in U}==actual
        quotient_checks+=1
        if all_low:
            rankone+=1;base=min(r);assert r=={base^x for x in span(y^base for y in r)}
        if len(comps)>1:hybrid+=1
        checks+=1
print('matching factor controls',checks,'rank-one admitted',rankone,'multiple SCCs',hybrid,'quotient controls',quotient_checks)
