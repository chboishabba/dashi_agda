"""Exact all-depth axial transverse Schur test of the volume-average cochain.
Uses the original periodic curl symbol and variational Schur conventions.
This is the Gaussian sector, not the nonlinear RG or a mass gap.
"""
import sympy as S


def twist_laplacian(L,z):
    # T^L=z, D=T-I. Adjoint over a unitary exact phase z.
    T=S.zeros(L)
    for i in range(L-1): T[i,i+1]=1
    T[L-1,0]=z
    D=T-S.eye(L)
    return D.conjugate().T*D


def actual(L,z):
    H=twist_laplacian(L,z)
    u=S.ones(L,1)
    # L^3 fine transverse copies per coarse transverse volume.
    response=H.inv(method='DM')*u
    assert (H*response-u).applyfunc(S.expand)==S.zeros(L,1)
    return S.simplify(L**3/(u.T*response)[0])


def predicted(L,z):
    w=S.simplify(2-z-S.conjugate(z))
    return S.simplify(w/(1-S.Rational(1,6)*(1-S.Rational(1,L**2))*w))


def main():
    count=0
    for z in (-1,S.I,-S.I):
        for L in (1,2,3,4,8,16,32):
            r=actual(L,z); p=predicted(L,z)
            assert r==p, (L,z,r,p); count+=1
            w=2-z-S.conjugate(z)
            assert bool(w<=r<=3*w);count+=1
            if z==-1: print('L',L,'axial p=pi exact stiffness',r,flush=True)
    t=S.symbols('t',real=True);L=S.symbols('L',positive=True,integer=True)
    w=4*S.sin(t/2)**2
    q=w/(1-(1-1/L**2)*w/6)
    assert S.simplify(S.series(q,t,0,6).removeO()-(t**2+(1-S.Rational(2,1)/L**2)*t**4/12))==0;count+=1
    assert S.limit((1-2/L**2)/12,L,S.oo)==S.Rational(1,12);count+=1
    print('EXACT',count,'PASS: twisted real-space inverse versus all-depth closed formula')
if __name__=='__main__': main()
