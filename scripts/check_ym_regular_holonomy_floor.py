"""Finite controls for genuine parallel-transported holonomy coercivity.
Not equilibrium sampling or a lower bound on the neutral transfer spectrum.
"""
from itertools import product, combinations
from fractions import Fraction as Q
import numpy as np
import sympy as sp


def geometry():
    n=0
    for N in (4,6,8,10):
        sites=list(product(range(N),repeat=3))
        def step(x,i,d=1):return tuple((v+(d if k==i else 0))%N for k,v in enumerate(x))
        active={(x,0) for x in sites if all(v%2==0 for v in x)}
        for x in sites:
            for i,j in combinations(range(3),2):
                edges={(x,i),(step(x,i),j),(step(x,j),i),(x,j)}
                assert len(edges&active)<=1;n+=1
        # Every removed edge has a three-edge detour in the same slice.
        for x,i in active:
            y=step(x,1)
            assert not ({(x,1),(y,0),(step(x,0),1)}&active);n+=1
        assert len(active)==N**3//8;n+=1
    return n


def rot(q):
    w,x,y,z=q
    return sp.Matrix([[1-2*(y*y+z*z),2*(x*y-w*z),2*(x*z+w*y)],
        [2*(x*y+w*z),1-2*(x*x+z*z),2*(y*z-w*x)],
        [2*(x*z-w*y),2*(y*z+w*x),1-2*(x*x+y*y)]])


def algebra():
    n=0;eye=sp.eye(3);singlet=sp.Matrix([int(i==j) for i in range(3) for j in range(3)])
    # Rational unit quaternions including two noncommuting rotations.
    qs=[(Q(3,5),Q(4,5),0,0),(Q(3,5),0,Q(4,5),0),
        (Q(1,2),Q(1,2),Q(1,2),Q(1,2)),(0,0,0,1)]
    gram=sp.zeros(3)
    for q in qs:
        R=rot(q);assert R.T*R==eye;n+=1
        assert sp.kronecker_product(R,R)*singlet==singlet;n+=1
        gram+=(R-eye).T*(R-eye)
    assert gram.is_positive_definite;n+=1
    two=sum(((rot(q)-eye).T*(rot(q)-eye) for q in qs[:2]),sp.zeros(3))
    assert two==sp.diag(Q(64,25),Q(64,25),Q(128,25));n+=1
    # Even two fully noncommuting loop holonomies leave a neutral singlet.
    H=sum(((sp.kronecker_product(rot(q),rot(q))-sp.eye(9)).T*(sp.kronecker_product(rot(q),rot(q))-sp.eye(9)) for q in qs),sp.zeros(9))
    assert H*singlet==sp.zeros(9,1);n+=1
    # Conjugation Gram on traceless real 3x3 matrices: simultaneous
    # commutator pairing of actual rotation holonomies (exact arithmetic).
    Rs=[rot(q) for q in qs]
    vec=lambda M:sp.Matrix(list(M))
    inv=vec(eye)
    C=sum(((sp.kronecker_product(R,R)-sp.eye(9)).T*(sp.kronecker_product(R,R)-sp.eye(9)) for R in Rs),sp.zeros(9))
    assert C.rank()==8;n+=1
    assert C*inv==sp.zeros(9,1);n+=1
    comm=0; form=0
    for R in Rs:
        X=R-sp.trace(R)*eye/3
        form+=(vec(X).T*C*vec(X))[0]
        for S in Rs:
            A=R*S-S*R;B=R*S*R.T*S.T-eye
            assert sp.trace(A.T*A)==sp.trace(B.T*B);n+=1
            comm+=sp.trace(A.T*A)
    assert comm==form and comm>0;n+=1
    return n


def shifts():
    rng=np.random.default_rng(369);n=0
    # SU2 normalized trace staples are linear in the unit quaternion.
    # Test arbitrary frozen staples, holonomy endpoint rotations, fixed axes,
    # and actual small paired right shifts. No sampling of a Wilson ensemble.
    def mul(a,b):
        return np.r_[a[0]*b[0]-a[1:]@b[1:],a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]
    def norm(a):return a/np.linalg.norm(a)
    def adj(q,x):return mul(mul(q,np.r_[0,x]),q*np.array([1,-1,-1,-1]))[1:]
    for beta in (0,1,8,64,1024):
        h=.25/np.sqrt(1+beta)
        for _ in range(128):
            X=norm(rng.normal(size=3));Y=rng.normal(size=3);Y=norm(Y-X*(Y@X))
            u=norm(rng.normal(size=4));staples=np.array([norm(rng.normal(size=4)) for i in range(6)])
            weights=rng.uniform(0,beta,size=6);v=weights@staples
            p=mul(u,np.r_[np.cos(h),np.sin(h)*Y]);m=mul(u,np.r_[np.cos(h),-np.sin(h)*Y])
            assert (p@v+m@v)/2>=u@v-3*beta*h*h-1e-10;n+=1
            # Displacement of both directions, if u nearly centralizes X.
            # Construct exact axis-aligned u as well as random u.
            for z in (u,np.r_[np.cos(.7),np.sin(.7)*X]):
                if np.linalg.norm(adj(z,X)-X)<h/4:
                    for sign in (-1,1):
                        zz=mul(z,np.r_[np.cos(h),sign*np.sin(h)*Y])
                        assert np.linalg.norm(adj(zz,X)-X)>=h/4;n+=1
    return n


if __name__=='__main__':
    a,b,c=geometry(),algebra(),shifts();print('PASS',a+b+c,'controls:',a,'lattice incidence,',b,'exact adjoint/singlet,',c,'paired shift numerical')
