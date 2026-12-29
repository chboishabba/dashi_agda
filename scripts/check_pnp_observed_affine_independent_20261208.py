from itertools import product
from random import Random
import sympy as sp

# Independent dense arithmetic, deliberately not the JavaScript sparse receiver.
def mv(A,x):
    return tuple(sum(a*b for a,b in zip(row,x))%3 for row in A)
def basis(A,n):
    rows=[]; piv=[]
    for row in A:
        v=list(row)
        for b,i in zip(rows,piv):
            c=v[i]; v=[(a-c*t)%3 for a,t in zip(v,b)]
        if any(v):
            i=next(j for j,a in enumerate(v) if a)
            rows.append([(a*v[i])%3 for a in v]);piv.append(i)
    return rows,piv
def section(B,p,q,n):
    x=[0]*n
    for b,i,t in reversed(list(zip(B,p,q))):
        x[i]=(t-sum(a*v for j,(a,v) in enumerate(zip(b,x)) if j!=i))%3
    assert mv(B,x)==q
    return x
rng=Random(369109); cases=points=sections=0
for n in range(1,6):
    for _ in range(60):
        A=[[rng.randrange(3) for j in range(n)] for i in range(rng.randrange(9))]
        B,p=basis(A,n)
        table={}
        for x in product(range(3),repeat=n):
            q=mv(B,x); y=mv(A,x)
            assert q not in table or table[q]==y
            table[q]=y;points+=1
        assert len(table)==3**len(B)
        for q in product(range(3),repeat=len(B)):
            x=section(B,p,q,n)
            assert mv(A,x)==table[q];sections+=1
        cases+=1
assert set(mv([[1]],x) for x in [(1,),(2,)])=={(1,),(2,)}
assert {(a+b)%3 for a,b in product((1,2),repeat=2)}=={0,1,2}
for n in (4,16,64,256):
    assert sp.Matrix([[1]*n]).rank()==1
    B,p=basis([[1]*n],n)
    for q in [(0,),(1,),(2,)]:assert mv(B,section(B,p,q,n))==q
for a,b in product((1,2),range(3)):
    assert {x for x in range(3) if (a*x+b)%3==x}=={x for x in range(3) if ((1-a)*x-b)%3==0}
print(dict(cases=cases, original_points=points, observation_sections=sections, dense_rank_controls=4, affine_cycle_controls=6))
