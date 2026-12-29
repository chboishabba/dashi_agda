"""Exact conditional bilinear variance identity; finite rational controls only."""
from fractions import Fraction as F
from itertools import product

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def matvec(A,v):return [dot(row,v) for row in A]
def cov(rows,weights,m):return [[sum(w*(x[i]-m[i])*(x[j]-m[j]) for x,w in zip(rows,weights)) for j in range(2)] for i in range(2)]
q=F(4,5);j=[(1-q)**2,-q];count=0
for a,b,c,d in product(range(-2,3),repeat=4):
    X=[(a,b),(c,d)]; w=[F(1,3),F(2,3)];m=[sum(z*x[i] for x,z in zip(X,w)) for i in range(2)];C=cov(X,w,m)
    for n in (1,2,3):
        A=[(tuple(sum(X[k][i] for k in ks)*F(1,n) for i in range(2)),__import__('math').prod(w[k] for k in ks)) for ks in product(range(2),repeat=n)]
        mean=dot(m,[j[i]*m[i] for i in range(2)])
        vals=[(sum(j[i]*u[i]*v[i] for i in range(2)),p*r) for u,p in A for v,r in A]
        assert sum(x*p for x,p in vals)==mean;count+=1
        actual=sum(p*(x-mean)**2 for x,p in vals)
        jm=[j[i]*m[i] for i in range(2)]
        expected=2*dot(jm,matvec(C,jm))/n+sum(j[i]*j[k]*C[i][k]**2 for i,k in product(range(2),repeat=2))/n**2
        assert actual==expected;count+=1
print(count,'exact joint bilinear mean/variance assertions PASS')
