"""Fourier transform of the original SB3 spatial plaquette adjacency.
Exact incidence/characteristic polynomial and numerical full-block checks.
No isotropic spectral estimate, no extrapolation in spatial coupling.
"""
from itertools import product, permutations
import numpy as np
import sympy as sp


def symbol(x):
    x1,x2,x3=x
    return np.array([[0,x3,x2],[x3,0,x1],[x2,x1,0]])


def run():
    exact=0; numerical=0
    x,y,z=sp.symbols('x y z', real=True); t=sp.Symbol('t')
    M=sp.Matrix([[0,z,y],[z,0,x],[y,x,0]])
    assert sp.expand(M.charpoly(t).as_expr()-(t**3-(x*x+y*y+z*z)*t-2*x*y*z))==0; exact+=1
    M0=M.subs({x:2,y:2,z:2}); A0=M0**2-4*sp.eye(3)
    assert A0==4*sp.ones(3); exact+=1
    M1=M.subs({x:0,y:0,z:2}); A1=M1**2-4*sp.eye(3)
    assert A0*A1!=A1*A0; exact+=1
    # Actual curvature at large temporal coupling, in units of beta.
    d=sp.Rational(11,420); o=sp.Rational(1,84)
    assert (d*sp.eye(3)+o*A0).eigenvals()=={sp.Rational(71,420):1,d:2}; exact+=1
    assert d-4*o==-sp.Rational(3,140); exact+=1
    for L in (5,6,8):
        sites=list(product(range(L),repeat=3)); n=len(sites)
        idx={s:i for i,s in enumerate(sites)}
        step=lambda s,i:tuple((v+(j==i))%L for j,v in enumerate(s))
        # Both edge and face carriers use axis 0,1,2; face label is its normal.
        inc=[[] for _ in range(3*n)]
        for b,s in enumerate(sites):
            for j in range(3):
                i,l=[k for k in range(3) if k!=j]; f=3*b+j
                for e in (3*b+i,3*idx[step(s,l)]+i,3*b+l,3*idx[step(s,i)]+l):
                    inc[e].append(f)
        assert all(len(v)==4 for v in inc); exact+=1
        adj=[set() for _ in range(3*n)]
        for edges in inc:
            for p in edges:adj[p].update(q for q in edges if q!=p)
        assert all(len(v)==12 for v in adj); exact+=1
        X=np.array(sites)
        face_center=np.array([(np.ones(3)-np.eye(3)[j])/2 for j in range(3)])
        edge_center=np.eye(3)/2
        for kidx in product(range(L),repeat=3):
            k=2*np.pi*np.array(kidx)/L; k=(k+np.pi)%(2*np.pi)-np.pi
            D=symbol(2*np.cos(k/2)); A=D@D-4*np.eye(3)
            F=np.exp(1j*(X[:,None,:]+face_center[None,:,:])@k)
            E=np.exp(1j*(X[:,None,:]+edge_center[None,:,:])@k)
            # Check literal original incidence on every root row and every
            # momentum, with no orientation mixing omitted.
            got=np.zeros((3,3),complex)
            for i in range(3):
                for f in inc[i]:got[i,f%3]+=F[f//3,f%3]/E[0,i]
            assert np.max(abs(got-D))<1e-10; numerical+=1
            got=np.zeros((3,3),complex)
            for i in range(3):
                for f in adj[i]:got[i,f%3]+=F[f//3,f%3]/F[0,i]
            assert np.max(abs(got-A))<1e-10; numerical+=1
            ev=np.linalg.eigvalsh(A)
            assert ev[0]>=-4-1e-10 and ev[-1]<=12+1e-10; numerical+=1
            assert 12-ev[-1]<=4*np.dot(k,k)/3+1e-10; numerical+=1
            assert np.max(abs(ev-np.array([0,0,12])))<=2*np.dot(k,k)+1e-10; numerical+=1
            for p in permutations(range(3)):
                assert np.max(abs(symbol(2*np.cos(k[list(p)]/2))-D[np.ix_(p,p)]))<1e-10; numerical+=1
    # Fixed physical momentum: validate the leading Taylor coefficient,
    # not an approximation for nonzero spatial restoration.
    for direction in ((1,0,0),(1,2,3),(1,-1,0)):
        direction=np.array(direction,dtype=float)
        for a in (1e-2,5e-3,2e-3):
            D=symbol(2*np.cos(a*direction/2))
            q=np.linalg.eigvalsh(D@D-4*np.eye(3))[-1]
            ratio=(12-q)/(a*a*(direction@direction))
            assert abs(ratio-4/3)<1e-3; numerical+=1
    print(f'PASS {exact} exact symbolic/incidence controls, {numerical} numerical Fourier controls')

if __name__=='__main__':run()
