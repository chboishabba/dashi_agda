"""Exact coordinate-debt controls and actual additive shell BCH polarization.
Finite tests only; no proof of uniform nonlinear chart locality or L5.
"""
import itertools as it
import random
import numpy as np
import sympy as sp
from check_ym_shell_connection_bracket import coarse_project, H, d, PAIRS


def coordinate_controls():
    n=0
    for seed in range(12):
        rng=random.Random(369+seed)
        mat=lambda:sp.Matrix(4,4,[rng.randint(-3,3) for _ in range(16)])
        B=mat();B=B+B.T;C=mat();C=C+C.T;T=mat();U=mat()
        Bp=B+T+T.T
        Cp=C+T.T*B+B*T+T.T*T+U+U.T
        J=sp.trace(U)-sp.trace(T*T)/2
        assert sp.trace(Cp)/2-sp.trace(Bp*Bp)/4-J==sp.trace(C)/2-sp.trace(B*B)/4;n+=1
        # A purely chart-induced first-order off-diagonal block is removable.
        Z=-T;Z2=T*T-U
        assert Bp+Z+Z.T==B;n+=1
        assert Cp+Z.T*Bp+Bp*Z+Z.T*Z+Z2+Z2.T==C;n+=1
        # Curvature-acceleration normal form with an exact orthonormal fibre.
        z=sp.Matrix(sp.symbols('z0:2'));q=sp.symbols('q');v=[*z,q]
        A=sp.Matrix([[sp.Rational(3,5),0],[sp.Rational(4,5),0],[0,1],[0,0]])
        P=A*A.T;F=A*z+sp.Matrix([-4*q,3*q,0,5*q])/5
        D=sp.Matrix([sum(rng.randint(-2,2)*a*b for a,b in it.combinations_with_replacement(v,2)) for _ in range(4)])
        delta=-A.T*D;Dp=D+A*delta
        assert A.T*Dp==sp.zeros(2,1);n+=1
        assert sp.expand((F.T*Dp)[0]-((F-A*z).T*D)[0])==0;n+=1
    return n


def curvature(a):
    return np.stack([np.roll(a[j],-1,i)-a[j]-np.roll(a[i],-1,j)+a[i] for i,j in PAIRS],axis=-2)


def links(a,i,j):
    return (a[i],np.roll(a[j],-1,i),-np.roll(a[i],-1,j),-a[j])


def second(a,b):
    # SU2 quaternion log bracket = 2 cross. This is D^2 F2[a,b].
    out=[]
    for i,j in PAIRS:
        x,y=links(a,i,j),links(b,i,j)
        out.append(sum(np.cross(x[k],y[l])+np.cross(y[k],x[l]) for k,l in it.combinations(range(4),2)))
    return np.stack(out,axis=-2)


def primitive(F):
    return np.stack([np.stack([H({I:F[...,k,c] for k,I in enumerate(PAIRS)})[(i,)] for i in range(4)]) for c in range(3)],axis=-1)


def actual_shells():
    N=8;rng=np.random.default_rng(369);n=0
    # Project localized input impulses onto actual successive stationary curvature images.
    def impulse(root,plane,color):
        f=np.zeros((N,)*4+(6,));f[(*root,plane)]=1
        return f[...,None]*np.eye(3)[color]
    def E(f,L):return np.stack([coarse_project(f[...,c],L) for c in range(3)],axis=-1)
    raw=[impulse((0,0,0,0),0,0),impulse((2,0,0,0),1,1),impulse((0,0,0,0),2,2),impulse((4,0,0,0),2,2)]
    F=[E(raw[0],1)-E(raw[0],2),E(raw[1],2)-E(raw[1],4),E(raw[2],4),E(raw[3],4)]
    W=[primitive(f) for f in F]
    for f,w in zip(F,W):
        assert np.max(abs(curvature(w)-f))<1e-10;n+=1
        assert np.max(abs(f.sum(axis=(0,1,2,3))))<1e-10;n+=1
    vals=[]
    for c in (2,3):
        x,y,z=W[0],W[1],W[c];fi,fj,fq=F[0],F[1],F[c]
        pairs=[second(y,z),second(x,z),second(x,y)]
        terms=[float(np.sum(f*b)) for f,b in zip((fi,fj,fq),pairs)]
        # Zero-moment subtraction in each oriented/color component.
        for f,b,t in zip((fi,fj,fq),pairs,terms):
            assert abs(np.sum(f*(b-b[0,0,0,0]))-t)<1e-10;n+=1
        # Independently polarize the cubic action through all eight signs.
        cubic=lambda a:np.sum(curvature(a)*second(a,a))/2
        mixed=sum(i*j*k*cubic(i*x+j*y+k*z) for i,j,k in it.product((-1,1),repeat=3))/8
        assert abs(mixed-sum(terms))<1e-10;n+=1
        vals.append(terms)
    V=np.array(vals);G=np.outer(V.sum(1),V.sum(1));assert np.max(abs(G-V@np.ones((3,3))@V.T))<1e-14;n+=1
    print('actual projected shell BCH placements',V.tolist(),'full Gram',G.tolist())
    return n


if __name__=='__main__':
    a=coordinate_controls();b=actual_shells();print('PASS',a+b,'controls:',a,'exact coordinate/normal-form,',b,'actual projected BCH')
