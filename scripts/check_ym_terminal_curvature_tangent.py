#!/usr/bin/env python3
"""Exact discrete curl/Hodge/reflection checks for the stationary curvature proof.
Finite algebra only: no continuous Wilson integration, limiting law or gap test.
"""
from itertools import combinations, product
import sympy as S
from check_ym_terminal_uv_moments import step


def exterior(u, degree):
    src=list(combinations(range(4),degree))
    dst=list(combinations(range(4),degree+1))
    return S.Matrix(len(dst),len(src),lambda i,j: sum(
        (-1)**k*u[a] for k,a in enumerate(dst[i])
        if dst[i][:k]+dst[i][k+1:]==src[j]))


def fourier():
    phases=list(product((1,-1),repeat=4))
    circle=[(1-t*t+2*S.I*t)/(1+t*t) for t in map(S.Rational,(1,2,3,4,5,6))]
    phases+= [tuple(circle[(j+k)%len(circle)] for j in range(4)) for k in range(6)]
    n=0
    for z in phases:
        u=[a-1 for a in z]; lam=S.expand(sum(a*S.conjugate(a) for a in u))
        d=exterior(u,1); b=exterior(u,2)
        def eq(a,c):
            return (a-c).applyfunc(S.expand)==S.zeros(*a.shape)
        assert eq(b*d,S.zeros(4,4)); n+=1
        assert eq(d*d.H+b.H*b,lam*S.eye(6)); n+=1
        if lam==0:continue
        p=(d*d.H/lam).applyfunc(S.expand)
        assert eq(p,p.H); n+=1
        assert eq(p*p,p); n+=1
        assert eq(p*d,d); n+=1
        assert eq(b*p,S.zeros(4,6)); n+=1
        assert S.expand(S.trace(p))==3; n+=1
    return n


def cube():
    x00,x01,x10,x11,y00,y01,y10,y11,z00,z01,z10,z11=S.symbols('x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11')
    def curl(a,b,c,d):return a+d-b-c
    e=(curl(y10,y11,z10,z11)-curl(y00,y01,z00,z01)
       -(curl(x10,x11,z01,z11)-curl(x00,x01,z00,z10))
       +curl(x01,x11,y01,y11)-curl(x00,x10,y00,y10))
    assert S.expand(e)==0
    return 1


def reflection():
    L=(4,6,4,4); sites=list(product(*(range(s) for s in L)))
    def ref(x,axis):
        return tuple((-v)%L[j] if j==axis else v for j,v in enumerate(x))
    def boundary(x,i,j):
        return ((x,i,1),(step(x,i,L),j,1),(step(x,j,L),i,-1),(x,j,-1))
    def coeff(word):
        out={}
        for x,i,s in word:out[(x,i)]=out.get((x,i),0)+s
        return {k:v for k,v in out.items() if v}
    n=0
    for axis in range(4):
        for x in sites:
            for i,j in combinations(range(4),2):
                w=boundary(x,i,j)
                moved=[(ref(step(y,k,L),axis),k,-s) if k==axis else (ref(y,axis),k,s) for y,k,s in w]
                y=list(ref(x,axis)); sign=1
                if axis in (i,j):y[axis]=(y[axis]-1)%L[axis];sign=-1
                target={k:sign*v for k,v in coeff(boundary(tuple(y),i,j)).items()}
                assert coeff(moved)==target; n+=1
    return n


if __name__=='__main__':
    counts=[cube(),fourier(),reflection()]
    print('cube, Fourier, oriented reflection:',counts,'PASS',sum(counts),'exact checks',flush=True)
