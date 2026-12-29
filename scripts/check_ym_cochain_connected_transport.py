"""Exact finite cochain transport and rooted residual bounds, not compact YM integration."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
import json


def row(m, sides, axes, b):
    c = Counter()
    for u in product(range(m), repeat=4):
        for s in product(range(m), repeat=len(axes)):
            x = [m*b[i]+u[i] for i in range(4)]
            for i,t in zip(axes,s): x[i] += t
            c[tuple(x[i]%sides[i] for i in range(4))] += F(1,m**4)
    return c


def run():
    checks=0
    # Factorized one-coordinate column masses and residue-averaged variation.
    for m in range(2,17):
        N=5*m
        for axis in [0,1]:
            rows=[]
            for b in range(5):
                c=Counter()
                for u in range(m):
                    for t in range(m if axis else 1):
                        c[(m*b+u+t)%N]+=F(1,m)
                rows.append(c)
            mass=F(m**axis,m)
            for x in range(N):
                assert sum(r[x] for r in rows)==mass;checks+=1
            assert sum(rows[0].values())==m**axis;checks+=1
            for residue in range(m):
                assert sum(v for x,v in rows[0].items() if x%m==residue)==mass;checks+=1
            for shift in range(-2*m,2*m+1):
                v=sum(sum(abs(r[(x+shift)%N]-r[x]) for r in rows) for x in range(m))/m
                assert v<=2*mass*min(F(1),F(abs(shift),m));checks+=1
    # Actual 4D curl-commuting stencil including periodic aliases.
    for m in [2,3]:
        sides=(2*m,)*4; b=(0,0,0,0)
        for i,j in [(0,1),(0,3),(1,2),(2,3)]:
            def shifted_row(axes,shift):
                q=list(b);q[shift]=1;return row(m,sides,axes,q)
            face=row(m,sides,(i,j),b)
            for k,l in [(i,j),(j,i)]:
                # forward fine difference in direction k, integrated face row,
                # equals coarse difference of the row along link direction l.
                diff=Counter()
                for x,w in face.items():
                    y=list(x);y[k]=(y[k]+1)%sides[k]
                    diff[tuple(y)]+=w;diff[x]-=w
                coarse=shifted_row((l,),k);base=row(m,sides,(l,),b)
                assert all(diff[x]==coarse[x]-base[x] for x in set(diff)|set(coarse)|set(base));checks+=1
            assert sum(face.values())==m*m;checks+=1
            assert all(sum(v for x,v in face.items() if tuple(t%m for t in x)==r)==F(1,m*m) for r in product(range(m),repeat=4));checks+=1
    # 1D factors prove composition of the actual tensor-product stencil.
    for m,n in product(range(2,5),repeat=2):
        for axis in [0,1]:
            def factor(k):
                r=Counter()
                for u in range(k):
                    for t in range(k if axis else 1):r[u+t]+=F(1,k)
                return r
            z=Counter()
            for a,w in factor(n).items():
                for b,v in factor(m).items():z[m*a+b]+=w*v
            assert z==factor(m*n);checks+=1
    # Exact neutral/contracting dimensions, signed zero-sum kernel in a 1D
    # transverse coordinate of a 4D curvature stencil (other factors sum out).
    for m in range(2,17):
        for n in range(2,17):
            a=F(m**2)*F(1,m**2)**(n-1)
            assert a==F(m)**(4-2*n);checks+=1
            assert (a==1 if n==2 else a<=F(1,m*m));checks+=1
        for shift in range(1,m):
            # translation invariant signed delta_r-delta_0, averaged over residues.
            diff=Counter()
            for x in range(m):
                diff[(x+shift)//m]+=F(1,m);diff[x//m]-=F(1,m)
            assert sum(abs(v) for v in diff.values())==F(2*shift,m);checks+=1
            assert sum(diff.values())==0;checks+=1
    # Direct signed 4D two-point residual transport via independent tensor
    # contraction (not just exponent arithmetic). The shift is in axis k.
    for m in range(2,9):
        N=4*m
        for k in range(4):
            # curvature in plane 01; row factor includes actual face sum.
            rows=[]
            for j in range(4):
                c=Counter()
                for u in range(m):
                    for t in range(m if j<2 else 1):
                        c[(u+t)%N]+=F(1,m)
                rows.append(c)
            def corr(j,r):
                c=rows[j]
                return [sum(w*c[(x+r-m*b)%N] for x,w in c.items()) for b in range(4)]
            other=prod(sum(corr(j,0)) for j in range(4) if j!=k)
            base=corr(k,0)
            assert other*sum(base)==1;checks+=1
            for r in range(-m,m+1):
                dif=[a-b for a,b in zip(corr(k,r),base)]
                assert sum(dif)==0;checks+=1
                assert other*sum(abs(v) for v in dif)<=2*min(F(1),F(abs(r),m));checks+=1
                if k>=2:
                    assert other*sum(abs(v) for v in dif)==2*F(abs(r),m);checks+=1
            # Direct n-leg delta kernel, rooted sums via the 4D tensor factors.
            for n in [3,4,5]:
                total=F(1)
                for j,c in enumerate(rows):
                    # independent sum over all coarse relative labels
                    total*=sum(sum(w*prod(c[(x-m*b)%N] for b in bs)
                                    for x,w in c.items())
                               for bs in product(range(4),repeat=n-1))
                assert total==F(m)**(4-2*n);checks+=1
    return {'checks':checks,'status':'PASS','scope':'exact additive cochain rows, curl commutation, composition, residue variation, rooted scaling and direct signed tensor contractions'}

if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True))
