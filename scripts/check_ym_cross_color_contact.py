#!/usr/bin/env python3
"""Actual averaged first-shell flat contact matrix, exact rational arithmetic.
Independent integer replay of Chart(1), Lift(1), rows, gram from
check_ym_two_depth_generated, check_ym_mixed_wave_generated,
check_ym_lifted_directed_strip. Optional --compare-owner cross-checks the
existing producer when its dependencies are available. No Wilson integration.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import factorial
import argparse

Z=(0,)*4
axes=range(4)

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def clean(a): return {k:v for k,v in a.items() if v}

def actual_rows():
    # Same relative edge selection and lifted 1/16 average as original owners.
    sites=list(product(range(2),repeat=4)); edges=[(x,i) for x in sites for i in axes]
    ids={e:i for i,e in enumerate(edges)}
    def step(x,i): return tuple((a+(j==i))%2 for j,a in enumerate(x))
    def shift(x,i): return tuple(int(j==i and x[i]==1) for j in axes)
    def isfree(p,i):
        return not (p[i]==0 and all(p[k]==0 for k in range(i+1,4)) or
                    p[i]==1 and all(p[k]==0 for k in axes if k!=i))
    free={e:j for j,e in enumerate(e for e in edges if isfree(*e))}
    assert len(free)==45
    avg=[]
    for i in axes:
        a=defaultdict(int)
        for p in sites:
            for edge,d in [((p,i),Z),((step(p,i),i),shift(p,i))]:
                if edge in free: a[free[edge],d]+=1
        avg.append(clean(a))
    U={}
    for x,i in edges:
        a=defaultdict(int)
        if (x,i) in free:a[free[x,i],Z]+=16
        if x[i]==1:
            for k,v in avg[i].items(): a[k]-=v
        U[x,i]=clean(a)
    A=[]
    for x in sites:
        for i,k in combinations(axes,2):
            a=defaultdict(int)
            for e,d,sign in [((x,i),Z,1),((step(x,i),k),shift(x,i),1),
                             ((step(x,k),i),shift(x,k),-1),((x,k),Z,-1)]:
                for (j,r),v in U[e].items():a[j,add(d,r)]+=sign*v
            A.append(clean(a))
    assert len(A)==96
    return A

def actual_gram():
    A=actual_rows()
    H=defaultdict(int)
    for a in A:
        for (i,r),v in a.items():
            for (j,s),w in a.items():H[i,j,sub(s,r)]+=v*w
    return {k:F(v,256) for k,v in H.items() if v}

def run(compare=False):
    H=actual_gram(); n=45; count=0
    assert len(H)==13793 and len({d for i,j,d in H})==33; count+=2
    diag=[H[i,i,Z] for i in range(n)]
    assert all(v>0 for v in diag);count+=n
    # Match previously executed pinned original Laurent trace moments.
    R={k:-v/40 for k,v in H.items()}
    for i in range(n):R[i,i,Z]=R[i,i,Z]+1
    assert sum(R[i,i,Z] for i in range(n))==F(24597,640);count+=1
    assert sum(v*v for v in R.values())==F(54488599,1638400);count+=1
    if compare:
        from check_ym_lifted_directed_strip import rows,gram
        from check_ym_mixed_wave_generated import Lift
        _,_,A,_=rows(Lift(1));actual=gram(A,A)
        assert H==actual;count+=len(H)
    # Per Lie component, normalized quadratic-score contact kernel.
    # Full dim(G) factor is external; actual H is the scalar-colour curl Gram.
    M=[[F(0) for j in range(n)] for i in range(n)]
    for (i,j,d),v in H.items():
        assert H[j,i,tuple(-x for x in d)]==v;count+=1
        assert v*v<=diag[i]*diag[j];count+=1
        M[i][j]+=v*v/(2*diag[i]*diag[j])
    assert all(M[i][j]==M[j][i] for i in range(n) for j in range(n));count+=n*n
    assert all(M[i][i]>=F(1,2) for i in range(n));count+=n
    # Exact PSD via symmetric LDL on the integrated contact matrix.
    L=[r[:] for r in M]; rank=0
    for k in range(n):
        p=L[k][k];assert p>=0;count+=1
        if p==0:
            assert all(L[i][k]==0 for i in range(k+1,n));count+=1
            continue
        rank+=1
        for i in range(k+1,n):
            for j in range(i,n):L[j][i]-=L[i][k]*L[j][k]/p; L[i][j]=L[j][i]
    total=sum(map(sum,M)); diagonal=sum(M[i][i] for i in range(n))
    assert total>F(n,2);count+=1
    print('actual first-shell contact matrix: 45 types, 33 H shifts; rank',rank)
    print('unit Lie dimension: total',total,float(total),'same-type sum',diagonal,float(diagonal),'single-root baseline',F(n,2))
    # Exact Gaussian two-colour energy moments via independent normals:
    # z_1=u, z_2=r*u+s*v, s^2=1-r^2. Direct Wick polynomial.
    import sympy as S
    u,v=S.symbols('u v')
    def moment(poly):
        out=0
        for (a,b),c in S.Poly(poly,u,v).terms():
            if a%2 or b%2:continue
            out+=c*(S.factorial2(a-1) if a else 1)*(S.factorial2(b-1) if b else 1)
        return S.simplify(out)
    for r0 in range(-12,13):
        r=S.Rational(r0,13);s=S.sqrt(1-r*r)
        a=(u*u-1)/2;b=((r*u+s*v)**2-1)/2
        assert moment(a)==moment(b)==0;count+=2
        assert moment(a*b)==r*r/2;count+=1
        assert moment(a*a)==moment(b*b)==S.Rational(1,2);count+=2
    # Pairing count for k labelled factors, used in global moment limit.
    def pairings(ids):
        if not ids:yield ();return
        for j in range(1,len(ids)):
            for rest in pairings(ids[1:j]+ids[j+1:]):yield ((ids[0],ids[j]),)+rest
    for k in range(0,11,2):
        assert sum(1 for _ in pairings(tuple(range(k))))==factorial(k)//(2**(k//2)*factorial(k//2));count+=1
    print(count,'exact assertions PASS; actual flat Hessian and Gaussian comparators only')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--compare-owner',action='store_true');run(p.parse_args().compare_owner)
