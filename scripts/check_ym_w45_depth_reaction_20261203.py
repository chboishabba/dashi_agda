"""Exact modular rank certificates for the averaged native curl, and depth ledger.
No nonlinear RG contraction or mass-gap claim.
"""
from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction as F
import numpy as np
import sympy as S

AX=range(4)
PLANES=list(combinations(AX,2))
PRIME=65521

def native(L,flags):
    sites=list(product(range(L),repeat=4))
    def step(x,i,t=1):return tuple(v+(t if j==i else 0) for j,v in enumerate(x))
    def label(x,i):return tuple(v//L for v in x),tuple(v%L for v in x),i
    def phase(r):return (-1)**sum(a*b for a,b in zip(r,flags))
    def tree(p,i):return p[i]<L-1 and all(p[j]==0 for j in range(i+1,4))
    def selected(p,i):return p[i]==L-1 and all(p[j]==0 for j in AX if j!=i)
    free=[(p,i) for p in sites for i in AX if not tree(p,i) and not selected(p,i)]
    ids={e:i for i,e in enumerate(free)}; n=len(free); scale=L**4
    C=np.zeros((4,n),dtype=np.int64)
    for i in AX:
        for p in sites:
            for t in range(L):
                r,z,j=label(step(p,i,t),i)
                if (z,j) in ids:C[i,ids[z,j]]+=phase(r)
    A=np.zeros((6*scale,n),dtype=np.int64)
    for a,p in enumerate(sites):
        for b,(i,j) in enumerate(PLANES):
            row=A[6*a+b]
            for x,k,s in ((p,i,1),(step(p,i),j,1),(step(p,j),i,-1),(p,j,-1)):
                r,z,k=label(x,k);sgn=s*phase(r)
                if (z,k) in ids:row[ids[z,k]]+=scale*sgn
                if z[k]==L-1:row-=sgn*C[k]
    return A

def rank_mod(A):
    A=A.copy()%PRIME;r=0
    for j in range(A.shape[1]):
        ids=np.flatnonzero(A[r:,j])
        if not len(ids):continue
        i=r+ids[0];A[[r,i]]=A[[i,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,PRIME)%PRIME
        ids=np.flatnonzero(A[r+1:,j])+r+1
        A[ids,j:]=(A[ids,j:]-A[ids,j,None]*A[r,j:])%PRIME
        r+=1
    return r

def main():
    count=0
    for L in (1,2,3,4):
        for flags in ((0,0,0,0),(1,0,0,0),(1,1,1,1)):
            a=native(L,flags);r=rank_mod(a)
            assert a.shape==(6*L**4,3*(L**4-1));count+=1
            assert r==a.shape[1];count+=1
            assert F(r,a.shape[0])==(1-F(1,L**4))/2;count+=1
        print('L',L,'rank',r,'variance mean',F(r,6*L**4),flush=True)
    for N in range(2,13):
        CR=N*N-1; CA=2*N*N
        coeff=lambda L:F(1,48)*(1-F(1,L**4))*(CA-6*CR)
        rep=lambda L:-F(CR,4)*(1-F(1,L**4))
        for k in range(12):
            L=2**k
            assert rep(2*L)-rep(L)==-F(15*CR,64*L**4);count+=1
            assert coeff(2*L)-coeff(L)==F(15*(CA-6*CR),768*L**4);count+=1
            assert sum(rep(2**(j+1))-rep(2**j) for j in range(k))==rep(L);count+=1
            assert -F(CR,4)-rep(L)==-F(CR,4*L**4);count+=1
    # Nonlinear constraint reaction: minimize x²/2+y²/2 with x+b*y²=q,
    # on the stationary y=0 branch. D²_xx L alone misses the y curvature.
    q,b,y=S.symbols('q b y',real=True)
    reduced=((q-b*y*y)**2+y*y)/2
    assert S.diff(reduced,y,2).subs(y,0)==1-2*b*q;count+=1
    assert S.diff(reduced,q,2).subs(y,0)==1;count+=1
    # Cubic envelope with nonlinear constraint B(x)=Lx+B2(x).
    t=S.symbols('t',real=True); x1,x2,y1,y2,c=S.symbols('x1 x2 y1 y2 c',real=True)
    # B=x+c*x*y, F=(x²+2y²)/2 + x²*y, constrained x=t, y=0 at first order.
    # Generic direct algebra for two-coordinate quadratic with arbitrary tangent.
    H=S.Matrix([[2,1],[1,3]]); L=S.Matrix([[1,2]]); T=H.inv()*L.T*(L*H.inv()*L.T).inv(); m=(L*H.inv()*L.T).inv()[0]
    v=T; w=S.Matrix([x2,y2]); B2=c*v[0]*v[1]
    cubic=(v.T*H*w)[0]+v[0]**2*v[1]
    assert S.simplify(cubic.subs(x2,-2*y2-B2)-(v[0]**2*v[1]-m*B2))==0;count+=1
    print('EXACT',count,'PASS; modular rank lower bound plus dimension upper bound; no physical promotion')
if __name__=='__main__': main()
