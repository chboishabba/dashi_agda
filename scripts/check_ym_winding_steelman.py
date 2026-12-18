#!/usr/bin/env python3
"""Finite controls for the shared retained score and odd-deck determinant.
No interacting continuum bound or verification of the inherited halo theorem.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
import math
import numpy as np


def mm(a, b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]


def check_likelihood():
    rng=Random(408); checks=0; adverse=0
    for l in (2,3,4):
        for _ in range(20):
            T=2*l; b=[[rng.randint(1,7) for _ in range(3)] for _ in range(3)]
            k=mm(b,list(zip(*b))); p=[[[int(i==j) for j in range(3)] for i in range(3)]]
            for j in range(3*T): p.append(mm(p[-1],k))
            z,z2,z3=(sum(p[t][i][i] for i in range(3)) for t in (T,2*T,3*T))
            chi=F(z*z3,z2*z2)-1; delta=1-F(z2,z*z)
            assert 0<=chi<=delta/(2*(1-delta));checks+=1
            score=[[rng.randrange(-5,6) for j in range(3)] for i in range(3)]
            rows=[]
            for path in product(range(3),repeat=l+1):
                x,y=path[0],path[-1]; w=math.prod(k[a][c] for a,c in zip(path,path[1:]))
                mu=F(w*p[l][y][x],z); rho=F(z*p[3*l][y][x],z2*p[l][y][x])
                # Partial retained information about the interior, not the entire path.
                h=path[1]%2; bd=(x,y); f=F(score[path[1]][path[2]])
                rows.append((mu,rho,h,bd,f))
            def moments(key,tilted=False):
                out={}
                for mu,rho,h,bd,f in rows:
                    j=key(h,bd); w=mu*rho if tilted else mu
                    mass,moment=out.get(j,(F(0),F(0)));out[j]=(mass+w,moment+w*f)
                return {j:v/w for j,(w,v) in out.items()}
            h0=moments(lambda h,bd:h); hb=moments(lambda h,bd:(h,bd)); h1=moments(lambda h,bd:h,True)
            eps=sum(w*abs(hb[h,bd]-h0[h]) for w,r,h,bd,f in rows)
            e2=sum(w*(hb[h,bd]-h0[h])**2 for w,r,h,bd,f in rows)
            err=sum(w*(r-1)*(f-h0[h]) for w,r,h,bd,f in rows)
            pair=sum(w*(r-1)*(hb[h,bd]-h0[h]) for w,r,h,bd,f in rows)
            mismatch=sum(w*r*abs(h1[h]-h0[h]) for w,r,h,bd,f in rows)
            proj=sum(w*(r-1)*h0[h] for w,r,h,bd,f in rows)
            full=sum(w*(r-1)*f for w,r,h,bd,f in rows)
            assert sum(w for w,r,h,bd,f in rows)==sum(w*r for w,r,h,bd,f in rows)==1
            assert sum(w*(r-1)**2 for w,r,h,bd,f in rows)==chi
            assert err==pair==full-proj
            assert e2<=10*eps
            assert err**2<=mismatch**2<=chi*e2<=chi*10*eps
            # Projection is not generally the entire score, and signs need not agree.
            adverse+=int(full*proj<0)
            checks+=5
    assert adverse>0;checks+=1
    print('PASS',checks,'exact shared-half conditional and weighted comparison controls; sign reversals',adverse)
    return checks


def matjet(a,b):
    return [sum((a[j]@b[i-j] for j in range(i+1)),np.zeros_like(a[0])) for i in range(3)]


def check_deck():
    rng=np.random.default_rng(369);checks=0
    for n in (3,4,5,6,8,10):
        for trial in range(4):
            # Actual block-ring geometry; indefinite local symmetric matrices,
            # noncommuting off-diagonal blocks and Taylor jets. Rational/integer exact.
            diagonal=[np.array([[20,int(rng.integers(-1,2))],[0,-20]],dtype=object) for _ in range(n)]
            for d in diagonal:d[1,0]=d[0,1]
            edges=[rng.integers(-1,2,(2,2)).astype(object) for _ in range(n)]
            jets=[]
            for _ in range(2):
                d=[rng.integers(-2,3,(2,2)).astype(object) for _ in range(n)];d=[x+x.T for x in d]
                e=[rng.integers(-2,3,(2,2)).astype(object) for _ in range(n)];jets.append((d,e))
            def make(d,e,phase,N=n):
                m=np.zeros((2*N,2*N),dtype=object)
                for j in range(N):
                    k=(j+1)%N;sg=phase if k==0 else 1
                    m[2*j:2*j+2,2*j:2*j+2]+=d[j%n]
                    m[2*j:2*j+2,2*k:2*k+2]+=sg*e[j%n]
                    m[2*k:2*k+2,2*j:2*j+2]+=sg*e[j%n].T
                return m
            p=[make(*x,1) for x in [(diagonal,edges),*jets]]
            m=[make(*x,-1) for x in [(diagonal,edges),*jets]]
            d=[make(*x,1,2*n) for x in [(diagonal,edges),*jets]]
            # Exact even/odd cover for powers of M² (including all jet positions).
            def init(a):
                r=matjet(a,a);r=[-x for x in r];r[0]+=26**2*np.eye(len(a[0]),dtype=object)
                v=[np.eye(len(a[0]),dtype=object),np.zeros_like(a[0]),np.zeros_like(a[0])]
                return r,v
            rp,vp=init(p);rm,vm=init(m);rd,vd=init(d)
            k0=(n+1)//2
            for k in range(1,k0+2):
                vp=matjet(vp,rp);vm=matjet(vm,rm);vd=matjet(vd,rd)
                for j in range(3):
                    a,b,c=(np.trace(v[j]) for v in (vp,vm,vd));assert a+b==c;checks+=1
                    if k<k0:assert a==b;checks+=1
            # Uniform gap by ||off-diagonal perturbation|| <=5, compared to diag ±20.
            for a in (p[0],m[0]):
                off=np.asarray(a,dtype=float)-np.diag(np.diag(np.asarray(a,dtype=float)))
                assert np.max(np.abs(off).sum(axis=1))<=5;checks+=1
            # Exact analytic Chebyshev tail bound, with floating determinant check only.
            lo,hi=15,25;q=(hi-lo)/(hi+lo)
            val=abs(np.linalg.slogdet(np.asarray(p[0],float))[1]-np.linalg.slogdet(np.asarray(m[0],float))[1])/2
            bound=2*n*q**k0/(k0*(1-q))
            assert val<=bound+1e-12;checks+=1
    print('PASS',checks,'exact odd-deck trace/jet identities and numerical determinant tail checks')
    return checks


def native():
    from check_ym_adjacent_forward import setup,calc
    # One fixed periodic transverse spatial sector, vary actual temporal extent.
    for T in (4,8):
        shape=(8,4,4,T);base=setup(shape,1,1)
        a=calc(shape,(1,1,1,1),base);b=calc(shape,(1,1,1,-1),base)
        print('T',T,'periodic',a,'antiperiodic',b,'winding curvature',a[0]-b[0],flush=True)

if __name__=='__main__':
    import sys
    if '--native' in sys.argv:native()
    else:print('TOTAL',check_likelihood()+check_deck())
