"""Independent recursive ternary synthesis and full-support code checks."""
from itertools import product
from random import Random
from functools import lru_cache
from sympy import Matrix

F=range(3); S=(1,2)
face={(a,b,c) for a,b,c in product(F,repeat=3) if (a+b-c)%3==0}
assert len(face)==9
for i,j in ((0,1),(0,2),(1,2)):
    assert {(x[i],x[j]) for x in face}==set(product(F,repeat=2))
assert (0,0,1) not in face

@lru_cache(None)
def convolution(a,b):
    return tuple(sum(a[i]*b[(r-i)%3] for i in F) for r in F)

def tree(hist):
    if not hist:return (1,0,0)
    if len(hist)==1:return hist[0]
    k=len(hist)//2
    return convolution(tree(hist[:k]),tree(hist[k:]))

def chain(hist):
    h=(1,0,0)
    for x in hist:h=convolution(h,x)
    return h

for a in S:
    assert tuple(sum(a*x%3==i for x in S) for i in F)==(0,1,1)
for n in range(13):
    h=tree([(0,1,1)]*n)
    brute=tuple(sum(sum(x)%3==i for x in product(S,repeat=n)) for i in F)
    assert h==brute==chain([(0,1,1)]*n)
T=Matrix([[int((j-i)%3 in S) for j in F] for i in F])
wide=[4,8,16,32,64,128,256]
for n in wide:
    assert tree([(0,1,1)]*n)[0]==(T**n)[0,0]==(2**n+2*(-1)**n)//3

def lower(n,rows,mode):
    domains=[S]*n; out=[]
    def new(a,b):
        i=len(domains);domains.append(tuple(F));out.append(tuple(sorted((a,b,(i,2)))))
        return (i,1)
    def fold(xs):
        if len(xs)==1:return xs[0]
        k=len(xs)//2
        return new(fold(xs[:k]),fold(xs[k:]))
    for row in rows:
        if len(row)<=3:out.append(row);continue
        if mode=='tree':
            k=len(row)//2;out.append(tuple(sorted((fold(row[:k]),fold(row[k:])))))
        else:
            p=new(row[0],row[1])
            for x in row[2:-2]:p=new(p,x)
            out.append(tuple(sorted((p,*row[-2:]))))
    return domains,out

def eliminate(domains,rows):
    fs=[]
    for row in rows:
        ids=tuple(i for i,_ in row)
        fs.append((ids,{x:int(sum(a*v for (_,a),v in zip(row,x))%3==0) for x in product(*(domains[i] for i in ids))}))
    left=set(range(len(domains)))
    while left:
        def boundary(i):return set().union(*(set(s) for s,t in fs if i in s))-{i}
        i=min(left,key=lambda j:(len(boundary(j)),j)); U=tuple(sorted(boundary(i)))
        active=[(s,t) for s,t in fs if i in s]; fs=[(s,t) for s,t in fs if i not in s]
        table={}
        for z in product(*(domains[j] for j in U)):
            x=dict(zip(U,z));N=0
            for v in domains[i]:
                x[i]=v; q=1
                for scope,t in active:q*=t[tuple(x[j] for j in scope)]
                N+=q
            table[z]=N
        fs.append((U,table));left.remove(i)
    ans=1
    for s,t in fs:assert not s;ans*=t[()]
    return ans
rng=Random(369104);cases=points=0
for n in range(9):
    for _ in range(24):
        H=[[rng.randrange(3) for _ in range(n)] for _ in range(rng.randrange(5))]
        R=[tuple((i,v) for i,v in enumerate(row) if v) for row in H]
        truth=sum(all(sum(a*b for a,b in zip(row,x))%3==0 for row in H) for x in product(S,repeat=n))
        for mode in ('chain','tree'):
            d,r=lower(n,R,mode); assert eliminate(d,r)==truth
        cases+=1;points+=2**n
G=[[2,0,2,1,1,2],[2,1,1,2,0,2],[2,2,0,2,1,1],[2,2,1,1,2,0],[2,1,2,0,2,1],[0,1,1,1,1,1]]
G=[[int(i==j) for j in range(6)]+r for i,r in enumerate(G)]
R=[tuple((i,v) for i,v in enumerate(row) if v) for row in G]
assert all(v%3==0 for v in Matrix(G)*Matrix(G).T)
assert sum(all(sum(a*b for a,b in zip(row,x))%3==0 for row in G) for x in product(S,repeat=12))==24
for mode in ('chain','tree'):
    d,r=lower(12,R,mode);assert eliminate(d,r)==24
print(dict(face=27,pair_projections=27,wide=len(wide),random_codes=cases,original_points=points,recursive_comparisons=2*cases,Golay=24,status='PASS'))
