#!/usr/bin/env python3
"""Exact finite controls for the coarse-reference corner cut-width obstruction.
No Wilson sampling or physical mass claim.
"""
from itertools import product, combinations
from fractions import Fraction as Q
from random import Random


def step(x,i,s=1):
    y=list(x);y[i]+=s;return tuple(y)


def edge(x,y):return tuple(sorted((x,y)))


def boundary(A):
    return {edge(x,step(x,i,s)) for x in A for i in range(3) for s in (-1,1) if step(x,i,s) not in A}


def component(A,root=(0,0,0)):
    if root not in A:return set()
    seen={root}; todo=[root]
    while todo:
        x=todo.pop()
        for i in range(3):
            for s in (-1,1):
                y=step(x,i,s)
                if y in A and y not in seen:seen.add(y);todo.append(y)
    return seen


def check(A):
    p=[len({tuple(v for j,v in enumerate(x) if i!=j) for x in A}) for i in range(3)]
    k=len(boundary(A));n=len(A)
    assert n*n<=p[0]*p[1]*p[2]
    assert k>=2*sum(p)
    assert k**3>=216*n*n
    return 3


def qmul(a,b):
    w,x,y,z=a;s,i,j,k=b
    return (w*s-x*i-y*j-z*k,w*i+x*s+y*k-z*j,w*j-x*k+y*s+z*i,w*k+x*j-y*i+z*s)


def inv(a):return a[0],-a[1],-a[2],-a[3]


def main():
    count=0
    for dims in ((2,2,2),(3,3,1),(3,2,2)):
        pts=list(product(*(range(d) for d in dims)))
        for mask in range(1<<len(pts)):
            A={x for j,x in enumerate(pts) if mask>>j&1}
            count+=check(A)
    rng=Random(369)
    for _ in range(400):
        A={(0,0,0)}
        for j in range(rng.randrange(1,200)):
            x=rng.choice(sorted(A));A.add(step(x,rng.randrange(3),rng.choice((-1,1))))
        count+=check(A)
        # A source/exterior cut meets the positive x ray by |C| steps.
        C=component(A);B=boundary(C);v=len(C)
        h=next(i for i in range(v+1) if (i+1,0,0) not in C)
        assert h<v and edge((h,0,0),(h+1,0,0)) in B;count+=1
    # Nested cubes give literal disjoint cut lists and width growth.
    used=set();widths=[];volumes=[];components=[]
    for r in range(8):
        C=set(product(range(-r,r+1),repeat=3));B=boundary(C)
        assert not (used&B);used|=B; widths.append(len(B));count+=1
        assert len(B)==6*(2*r+1)**2;count+=1
        volumes.append(len(C));components.append(C);m=r+1
        ball={x for x in product(range(-m+1,m),repeat=3) if sum(map(abs,x))<m}
        for x in ball:
            assert sum(x in C0 for C0 in components)>=m-sum(map(abs,x));count+=1
        assert sum(volumes)>= (m**4+2*m*m)//3;count+=1
        assert max(widths)**3>=24*(m**3+2*m)**2;count+=1
    # Exact l1 ball and integrated growth for all horizons.
    for m in range(1,17):
        n=sum(m-sum(map(abs,x)) for x in product(range(-m+1,m),repeat=3) if sum(map(abs,x))<m)
        assert 3*n==m**4+2*m*m;count+=1
    # Actual reference-corner H-word, fine coordinates all identity.
    I=(Q(1),Q(0),Q(0),Q(0));H=(Q(3,5),Q(4,5),Q(0),Q(0))
    for b in range(2,6):
        for i,j in combinations(range(4),2):
            transverse=[k for k in range(4) if k not in (i,j)]
            for u,v in product(range(b),repeat=2):
                # Corner plaquette base: both crossed coordinates at b-1.
                x=[0]*4;x[i]=x[j]=b-1;x[transverse[0]]=u;x[transverse[1]]=v
                x=tuple(x)
                box=lambda z:tuple(t//b for t in z)
                r=box(x);ri=box(step(x,i));rj=box(step(x,j))
                assert ri==step(r,i) and rj==step(r,j);count+=1
                # Four coarse reference edges are H_(r,i),H_(r+i,j),
                # H_(r+j,i)^-1,H_(r,j)^-1; vary only the parallel pair.
                values={}
                for s,t in product((-1,1),repeat=2):
                    a=H if s==1 else inv(H);c=H if t==1 else inv(H)
                    w=qmul(qmul(qmul(a,I),inv(c)),I)
                    wb=qmul(inv(a),c)
                    values[s,t]=w[0]+wb[0]
                pair=sum(s*t*v for (s,t),v in values.items())/4
                assert pair==Q(32,25)>0;count+=1
    print(f'{count} exact finite assertions PASS')

if __name__=='__main__':main()
