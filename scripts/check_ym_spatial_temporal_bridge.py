#!/usr/bin/env python3
"""Exact spatial relative filling and two-boundary covariance controls.
Linearized actual dyadic chart and finite rational path weights only.
Not continuous Wilson integration or physical gap verification.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as s

D=3
steps=[tuple(int(i==j) for i in range(D)) for j in range(D)]
zero=(0,)*D

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def sub(x,y): return add(x,neg(y))
def axis(v): return next(i for i,t in enumerate(v) if t)
def mod(x,n): return tuple(t%n for t in x)
def treepath(y): return [steps[i] for i in range(D) for _ in range(y[i])]
def reverse(path): return [neg(v) for v in path[::-1]]
def fold(root,path,n):
    x=root
    for v in path:
        i=axis(v)
        if v[i]>0: yield (mod(x,n),i),1
        else: yield (mod(add(x,v),n),i),-1
        x=add(x,v)

def integral(U,root,path,n): return sum(sig*U[e] for e,sig in fold(root,path,n))

def filling(root,path,n):
    path=list(path); out=Counter()
    # Swap adjacent distinct axes until sorted. Each exchange is one
    # literal oriented plaquette, and same-axis consecutive reversals cancel.
    for j in range(1,len(path)):
        k=j
        while k and axis(path[k-1])>axis(path[k]):
            x=root
            for v in path[:k-1]: x=add(x,v)
            u,v=path[k-1:k+1]; i,l=axis(u),axis(v)
            base=add(add(x,u if u[i]<0 else zero),v if v[l]<0 else zero)
            sign=u[i]*v[l]*(-1 if i>l else 1)
            out[(mod(base,n),min(i,l),max(i,l))]+=sign
            path[k-1],path[k]=v,u; k-=1
    assert all(sum(v[i] for v in path)==0 for i in range(D))
    return {p:c for p,c in out.items() if c}

def curl(U,n):
    return {(x,i,j):U[x,i]+U[mod(add(x,steps[i]),n),j]-U[mod(add(x,steps[j]),n),i]-U[x,j]
            for x in product(range(n),repeat=D) for i in range(D) for j in range(i+1,D)}

checks=0
rng=Random(369)
for n in (4,6,8):
    roots=list(product(range(0,n,2),repeat=D))
    local=list(product(range(2),repeat=D))
    links={(x,i) for x in product(range(n),repeat=D) for i in range(D)}
    trees=set(); selected=set(); relatives={}; rows={}
    for root in roots:
        for y in local:
            x=add(root,y)
            if y!=zero:
                i=max(k for k in range(D) if y[k]); trees.add((sub(x,steps[i]),i))
        for i in range(D): selected.add((add(root,steps[i]),i))
    for root in roots:
        for y in local:
            x=add(root,y)
            for i in range(D):
                e=(x,i)
                if e in trees or e in selected: continue
                y2=add(y,steps[i]); cross=y2[i]==2
                offset=sub(y2,tuple(2*t for t in steps[i])) if cross else y2
                path=treepath(y)+[steps[i]]+reverse(treepath(offset))
                if cross: path+=reverse([steps[i]]*2)
                rows[e]=filling(root,path,n)
                relatives[e]=(root,i,cross)
                assert len(rows[e])>0
                checks+=1
    assert trees|selected|set(relatives)==links; checks+=1
    col=Counter()
    for row in rows.values():
        for p,c in row.items(): col[p]+=abs(c)
    R=max(sum(abs(c) for c in row.values()) for row in rows.values())
    C=max(col.values())
    # The exact filling matrix P gives V=P dU and ||V||^2 <= R C ||dU||^2.
    # Build the actual averaged tangent at fixed Q, in tree gauge. All
    # translated paths cross once; their mean is W0 plus relative terms.
    for nt in (2,3,5):
        energies=[]; ve=0; us=[{e:0 for e in links}]
        for t in range(1,nt):
            V={e:rng.randrange(-3,4) for e in relatives}
            base={e:8*V.get(e,0) for e in links}
            W={}
            for root in roots:
                for i in range(D):
                    value=sum(integral(base,add(root,y),[steps[i]]*2,n) for y in local)
                    assert value%8==0; checks+=1
                    W[root,i]=-value//8
            U=dict(base)
            for root in roots:
                for i in range(D): U[add(root,steps[i]),i]=W[root,i]
            for e,(root,i,cross) in relatives.items():
                if cross: U[e]+=W[root,i]
            for root in roots:
                for i in range(D):
                    assert sum(integral(U,add(root,y),[steps[i]]*2,n) for y in local)==0
                    checks+=1
            B=curl(U,n)
            for e,row in rows.items():
                assert sum(c*B[p] for p,c in row.items())==8*V[e]
                checks+=1
            ev=sum((8*v)**2 for v in V.values()); ed=sum(v*v for v in B.values())
            assert ev<=R*C*ed; checks+=1
            ve+=ev; energies.append(ed); us.append(U)
        us.append({e:0 for e in links})
        et=sum((u[e]-v[e])**2 for u,v in zip(us,us[1:]) for e in links)
        assert ve<=R*C*(sum(energies)+et); checks+=1
    print('spatial side',n,'relative filling row/column',R,C)

# Exact mixed derivative and retained-history covariance decomposition.
# A positive nonproduct two-link transfer; not a continuous gauge integral.
xs=list(product((0,1),repeat=2))
M=[F(1),F(2),F(3),F(2)]
K=[[M[i]*M[j]*F(2**sum(a==b for a,b in zip(x,y)),4) for j,y in enumerate(xs)] for i,x in enumerate(xs)]
t,z=s.symbols('t z')
for n in (2,3,4,5):
    for i,j in product(range(4),repeat=2):
        cells=[]
        for mid in product(range(4),repeat=n-1):
            path=(i,)+mid+(j,)
            w=F(1)
            for u,v in zip(path,path[1:]):w*=K[u][v]
            A=xs[mid[0]][0]-xs[i][0]
            B=xs[mid[-1]][1]-xs[j][1]
            retained=tuple(sum(xs[k])%2 for k in mid)
            cells.append((w,A,B,retained))
        W=sum(c[0] for c in cells)
        ex=lambda f:sum(c[0]*f(c) for c in cells)/W
        a,b,ab=ex(lambda c:c[1]),ex(lambda c:c[2]),ex(lambda c:c[1]*c[2])
        cov=ab-a*b
        p=s.Poly(s.expand(t*a+z*b+t*z*ab-(t*a+z*b)**2/2),t,z)
        assert p.coeff_monomial(t*z)==cov;checks+=1
        groups={r:[c for c in cells if c[3]==r] for r in {c[3] for c in cells}}
        resid=F(0); meanab=F(0)
        for cc in groups.values():
            w=sum(c[0] for c in cc)
            aa=sum(c[0]*c[1] for c in cc)/w
            bb=sum(c[0]*c[2] for c in cc)/w
            aabb=sum(c[0]*c[1]*c[2] for c in cc)/w
            resid+=w/W*(aabb-aa*bb); meanab+=w/W*aa*bb
        assert cov==resid+meanab-a*b;checks+=1
# Massless Gaussian mode: Dirichlet interval mixed stiffness 1/n.
for n in range(2,41):
    # H_n = tridiagonal(2,-1,-1); exact inverse formula.
    col=[F(n-k,n) for k in range(1,n)]
    for k,v in enumerate(col):
        assert 2*v-(col[k-1] if k else 0)-(col[k+1] if k+1<len(col) else 0)==(1 if k==0 else 0)
        checks+=1
    assert col[-1]==F(1,n);checks+=1
print(f'{checks} exact assertions PASS')
