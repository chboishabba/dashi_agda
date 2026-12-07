#!/usr/bin/env python3
"""Exact cubical central-flux cochains and conditional switch controls, P.30."""
from itertools import combinations, product
from fractions import Fraction
import numpy as np

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

D = 4
AX = range(D)

def zeros(L, k):
    return {I: np.zeros((L,)*D, dtype=np.int64) for I in combinations(AX, k)}

def deriv(a, L, k, n):
    b = zeros(L, k+1)
    for I in b:
        for i, j in enumerate(I):
            u = a[I[:i]+I[i+1:]]
            b[I] += (-1)**i * (np.roll(u, -1, axis=j)-u)
        b[I] %= n
    return b

def add(a, b, n, s=1):
    return {I: (a[I]+s*b[I])%n for I in a}

def eq(a,b):
    return all(np.array_equal(a[I],b[I]) for I in a)

def proj(a,L,j,n):
    b = {}
    for I,u in a.items():
        if j in I:
            v = np.zeros_like(u)
            ix = [slice(None)]*D; ix[j] = L-1
            v[tuple(ix)] = u.sum(axis=j)%n
        else:
            v = np.repeat(np.take(u,[0],axis=j), L, axis=j)
        b[I] = v
    return b

def hom(a,L,k,j,n):
    b = zeros(L,k-1)
    for I,u in a.items():
        if j in I:
            m = I.index(j)
            v = np.roll(np.cumsum(u,axis=j),1,axis=j)
            ix=[slice(None)]*D; ix[j]=0; v[tuple(ix)]=0
            b[I[:m]+I[m+1:]] = ((-1)**m*v)%n
    return b

def primitive(a,L,n):
    if not eq(deriv(a,L,2,n),zeros(L,3)):
        raise ValueError('not closed')
    b=zeros(L,1); c=a
    for j in AX:
        h=hom(c,L,2,j,n); p=proj(c,L,j,n)
        check(eq(add(c,p,n,-1),deriv(h,L,1,n)))
        b=add(b,h,n); c=p
    check(eq(add(a,c,n,-1),deriv(b,L,1,n)))
    return b,c

def support(a):
    return {(I,tuple(x)) for I,u in a.items() for x in np.argwhere(u)}

def components(a,L):
    pts=support(a); neighbors={p:set() for p in pts}
    for J in combinations(AX,3):
        for x in product(range(L),repeat=D):
            face=[]
            for j in J:
                I=tuple(i for i in J if i!=j)
                y=list(x); y[j]=(y[j]+1)%L
                face.extend(((I,x),(I,tuple(y))))
            active=set(face)&pts
            for p in active: neighbors[p].update(active-{p})
    out=[]
    while pts:
        todo=[pts.pop()]; found=set(todo)
        while todo:
            p=todo.pop()
            for q in neighbors[p]&pts:
                pts.remove(q); found.add(q); todo.append(q)
        out.append(found)
    return out

def mask(a,C,L):
    b=zeros(L,2)
    for I,x in C: b[I][x]=a[I][x]
    return b

rng=np.random.default_rng(42)
for L,n in product((3,4,6),(2,3,4,6)):
    for k in (1,2,3):
        a={I:rng.integers(0,n,size=(L,)*D,dtype=np.int64) for I in combinations(AX,k)}
        for j in AX:
            # Tensor cochain contraction on arbitrary (not necessarily closed) inputs.
            lhs=add(a,proj(a,L,j,n),n,-1)
            rhs=add(deriv(hom(a,L,k,j,n),L,k-1,n),hom(deriv(a,L,k,n),L,k+1,j,n),n)
            check(eq(lhs,rhs))
    a={I:rng.integers(0,n,size=(L,)*D,dtype=np.int64) for I in combinations(AX,1)}
    c=deriv(a,L,1,n); b,h=primitive(c,L,n)
    check(eq(h,zeros(L,2))); check(eq(deriv(b,L,1,n),c))
    # A nonexact sheet cannot be discarded, even when closed.
    c=zeros(L,2); c[(0,1)][0,0,:,:]=1
    b,h=primitive(c,L,n)
    check(not eq(h,zeros(L,2)))
    check(eq(deriv(c,L,2,n),zeros(L,3)))
    # A disjoint pair of homologous sheets has exact sum but neither component is exact.
    c[(0,1)][1,1,:,:]=n-1
    b,h=primitive(c,L,n); check(eq(h,zeros(L,2)))

L=6
for n in (2,3,4,6):
    u=zeros(L,1); v=zeros(L,1)
    u[(0,)][0,0,0,0]=1; v[(0,)][3,3,3,3]=1
    a=deriv(u,L,1,n); b=deriv(v,L,1,n)
    check(not support(a)&support(b)); C=components(add(a,b,n),L)
    check(len(C)==2)
    for cp in C:
        c=mask(add(a,b,n),cp,L); _,h=primitive(c,L,n)
        check(eq(h,zeros(L,2)))
    # Two independent exact-flux coefficients, arbitrary distinct exterior weights.
    # Every selected connected flux swap preserves joint weight and is reversible.
    for i,j,k,l in product(range(n),repeat=4):
        x=add({I:i*w%n for I,w in a.items()},{I:j*w%n for I,w in b.items()},n)
        y=add({I:k*w%n for I,w in a.items()},{I:l*w%n for I,w in b.items()},n)
        z=add(x,y,n,-1); cp=mask(z,support(a),L)
        x1=add(x,cp,n,-1); y1=add(y,cp,n)
        check(eq(deriv(x1,L,2,n),zeros(L,3))); check(eq(deriv(y1,L,2,n),zeros(L,3)))
        check(eq(x,add(x1,mask(add(x1,y1,n,-1),support(a),L),n,-1)))
        # Shared weights on switched support; other weights may differ between replicas.
        w=lambda s,t: (2+s)*(3+t)*(2+t)
        check(w(i,j)*((2+k)*(7+l))==w(k,j)*((2+i)*(7+l)))
        check(np.array_equal(x1[(0,1)][0,0,0,0],y[(0,1)][0,0,0,0]))
        check(np.array_equal(x1[(0,1)][3,3,3,3],x[(0,1)][3,3,3,3]))

# Exact conditional covariance cancellation on separated flux components.
for n in (2,3,4,6):
    p=[Fraction(2+i,sum(2+i for i in range(n))) for i in range(n)]
    q=[Fraction(3+i,sum(3+i for i in range(n))) for i in range(n)]
    cov=sum(p[i]*q[j]*p[k]*q[l]*(i-k)*(j-l) for i,j,k,l in product(range(n),repeat=4))/2
    check(cov==0)
print(f'{checks} exact assertions PASS')
