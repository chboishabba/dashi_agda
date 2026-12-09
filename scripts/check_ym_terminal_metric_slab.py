#!/usr/bin/env python3
"""Exact finite source tests for the metric Gram and slab influence barrier."""
from fractions import Fraction as Q
from itertools import product, combinations, permutations
import sympy as S

D=4; axes=range(D); pairs=list(combinations(axes,2)); signs=list(product((-1,1),repeat=2))
L=3; sites=list(product(range(L),repeat=D)); I=(1,0,0,0)

def mul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def step(x,i,s):return tuple((v+s*(i==j))%L for j,v in enumerate(x))
def edge(U,x,i,s):return U[x,i] if s==1 else inv(U[step(x,i,-1),i])
def loop(U,x,i,j,s,t):
    y=step(x,i,s); z=step(x,j,t); w=step(y,j,t)
    return mul(mul(mul(edge(U,x,i,s),edge(U,y,j,t)),edge(U,w,i,-s)),edge(U,z,j,-t))
def gram(U,x):
    fs=[]; es=[]
    for i,j in pairs:
        ps=[(s*t,loop(U,x,i,j,s,t)) for s,t in signs]
        fs.append(tuple(sum(s*p[k] for s,p in ps)/Q(4) for k in (1,2,3)))
        es.append(sum(1-p[0] for _,p in ps)/Q(4))
    G=S.Matrix(6,6,lambda i,j:es[i] if i==j else dot(fs[i],fs[j])/2)
    return G,fs

def oriented(G,i,j,k,l):
    if i==j or k==l:return 0
    return (1 if i<j else -1)*(1 if k<l else -1)*G[pairs.index(tuple(sorted((i,j)))),pairs.index(tuple(sorted((k,l))))]
def stress(G):
    return S.Matrix(4,4,lambda i,j:(S.trace(G)/2 if i==j else 0)-sum(oriented(G,i,k,j,k) for k in axes))
def wedge_derivative(h):
    return S.Matrix(6,6,lambda r,c:-(h[pairs[r][0],pairs[c][0]]*int(pairs[r][1]==pairs[c][1])+int(pairs[r][0]==pairs[c][0])*h[pairs[r][1],pairs[c][1]]-h[pairs[r][0],pairs[c][1]]*int(pairs[r][1]==pairs[c][0])-int(pairs[r][0]==pairs[c][1])*h[pairs[r][1],pairs[c][0]]))
def metric():
    pool=[I,(0,1,0,0),(0,0,1,0),(0,0,0,1),(Q(3,5),Q(4,5),0,0),(Q(5,13),0,Q(12,13),0),(Q(8,17),0,0,Q(15,17))]
    U={(x,i):pool[(sum((j+2)*v for j,v in enumerate(x))+i*i+2*i)%len(pool)] for x in sites for i in axes}
    gauge={x:pool[(sum(x)+2*x[1])%len(pool)] for x in sites}
    V={(x,i):mul(mul(gauge[x],u),inv(gauge[step(x,i,1)])) for (x,i),u in U.items()}
    counts=0; total=0; original=0
    for x in sites:
        G,f=gram(U,x); H,_=gram(V,x)
        assert G==H; counts+=36
        for i in range(6):
            assert G[i,i]>=dot(f[i],f[i])/2;counts+=1
        T=stress(G);assert S.trace(T)==0;counts+=1
        total+=S.trace(G);original+=sum(1-loop(U,x,i,j,1,1)[0] for i,j in pairs)
        for i in axes:
            for j in range(i,D):
                h=S.zeros(4);h[i,j]=1;h[j,i]=1
                d=S.trace(h)/2*S.trace(G)+S.trace(wedge_derivative(h)*G)
                assert d==T[i,j]*(1 if i==j else 2);counts+=1
    assert total==original;counts+=1
    x=(0,0,0,0);G,_=gram(U,x);T=stress(G)
    for p in permutations(axes):
        for s in product((-1,1),repeat=D):
            def pull(y):return tuple(sum(s[j]*y[j] for j in axes if p[j]==i)%L for i in axes)
            R={(y,j):edge(U,pull(y),p[j],s[j]) for y in sites for j in axes}
            H,_=gram(R,x)
            expected=S.Matrix(6,6,lambda i,j: s[pairs[i][0]]*s[pairs[i][1]]*s[pairs[j][0]]*s[pairs[j][1]]*oriented(G,p[pairs[i][0]],p[pairs[i][1]],p[pairs[j][0]],p[pairs[j][1]]))
            assert H==expected;counts+=36
            assert stress(H)==S.Matrix(4,4,lambda i,j:s[i]*s[j]*T[p[i],p[j]]);counts+=16
    print('metric source exact checks',counts,'original deficit',total,flush=True)
    return counts

def barrier():
    count=0
    for k,e in ((Q(1,5),Q(1,10)),(Q(1,4),Q(1,8)),(Q(1,2),Q(1,16))):
        r=Q(1,2); assert k+e*(r+1/r)<=1;count+=1
        for n in range(1,33):
            # Layer row majorant; free right end lacks a forward neighbour.
            A=S.eye(n)*(1-k)
            for i in range(n-1):A[i,i+1]=-e;A[i+1,i]=-e
            b=S.zeros(n,1);b[0]=e
            u=A.inv(method='DM')*b
            for i in range(n):
                assert 0<=u[i]<=r**(i+1);count+=1
            assert u[0]<=r;count+=1
    print('slab barrier exact checks',count,flush=True);return count

if __name__=='__main__':print('PASS',metric()+barrier(),'exact checks; finite comparator, not physical RG or continuum acceptance')
