"""Independent finite checks of the §101 information-set contraction.
No JS imports; SymPy supplies the independent NAE transfer matrix.
"""
from itertools import product
from random import Random
from sympy import Matrix

S=(1,2)
assert all(((u+v)%3!=0)==(u==v) for u,v in product(S,repeat=2))
assert all(((x+s*y)%3!=0)==(y==s*x%3) for x,y,s in product(S,repeat=3))
assert all(((u+v+w)%3!=0)==(not(u==v==w)) for u,v,w in product(S,repeat=3))

def count_original(H,m):
    return sum(all(sum(a*b for a,b in zip(row,y))%3==0 for row in H) for y in product(S,repeat=m))

def rank3(H,m):
    A=[list(row) for row in H];p=0
    for j in range(m):
        i=next((i for i in range(p,len(A)) if A[i][j]%3),None)
        if i is None:continue
        A[p],A[i]=A[i],A[p];q=A[p][j]%3;A[p]=[x*q%3 for x in A[p]]
        for k in range(len(A)):
            if k!=p:
                q=A[k][j];A[k]=[(x-q*y)%3 for x,y in zip(A[k],A[p])]
        p+=1
    return A[:p]

def count_chart(H,m):
    R=rank3(H,m);piv=[next(i for i,v in enumerate(r) if v) for r in R]
    free=[i for i in range(m) if i not in piv];N=0
    for x in product(S,repeat=len(free)):
        y=[0]*m
        for i,v in zip(free,x):y[i]=v
        for i,r in zip(piv,R):y[i]=-sum(r[j]*y[j] for j in free)%3
        N+=int(all(y))
    return N

rng=Random(369101);cases=points=0
for m in range(9):
    for _ in range(40):
        H=[[rng.randrange(3) for _ in range(m)] for _ in range(rng.randrange(6))]
        assert count_original(H,m)==count_chart(H,m)
        cases+=1;points+=2**m

P=list(product(S,repeat=2))
T=Matrix([[int(u[1]==v[0] and not(u[0]==u[1]==v[1])) for v in P] for u in P])
assert T==Matrix([[0,1,0,0],[0,0,1,1],[1,1,0,0],[0,0,1,0]])
reported={4:10,8:68,16:3194,32:7049156,64:34335360355130,128:814611591808161107664147908}
for n,N in reported.items():
    assert (Matrix([[1]*4])*T**(n-2)*Matrix([1]*4))[0]==N
    if n<=16:assert sum(all(not(a==b==c) for a,b,c in zip(x,x[1:],x[2:])) for x in product(S,repeat=n))==N
G=[[2,0,2,1,1,2],[2,1,1,2,0,2],[2,2,0,2,1,1],[2,2,1,1,2,0],[2,1,2,0,2,1],[0,1,1,1,1,1]]
G=[[int(i==j) for j in range(6)]+r for i,r in enumerate(G)]
assert all(v%3==0 for v in Matrix(G)*Matrix(G).T)
assert count_original(G,12)==count_chart(G,12)==24
print(dict(pair=4,signed_pair=8,triple=8,generic_codes=cases,original_words=points,NAE_transfer=len(reported),Golay=24,status='PASS'))
