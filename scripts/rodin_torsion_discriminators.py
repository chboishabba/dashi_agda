"""Synthetic Biot-Savart and helicity discriminators, not apparatus data."""
import numpy as np
import sympy as s


def center(p,q,R=2.,r=.5,N=32768):
    t=2*np.pi*np.arange(N)/N
    a=R+r*np.cos(q*t); da=-r*q*np.sin(q*t)
    cp,sp=np.cos(p*t),np.sin(p*t)
    x=np.stack((a*cp,a*sp,r*np.sin(q*t)),axis=1)
    dx=np.stack((da*cp-p*a*sp,da*sp+p*a*cp,r*q*np.cos(q*t)),axis=1)
    # B/(mu0 I/4pi), at origin. Center lies off the wire.
    return 2*np.pi*np.mean(np.cross(dx,-x)/np.linalg.norm(x,axis=1)[:,None]**3,axis=0)


def selftest():
    count=0
    for p in (1,2,5):
        for q in (1,3,12):
            b=center(p,q); mirror=center(p,-q); reverse=center(-p,-q)
            assert np.isclose(b[2],mirror[2]) and b[2]>0
            assert np.allclose(reverse,-b)
            assert np.allclose(center(p,q,N=16384),b,atol=1e-10)
            # Nonzero integer q averages the same periodic radial integrand.
            assert np.isclose(b[2]/p,center(1,1)[2])
            count+=1
    # Uniformly distributed rotated poloidal loops cancel at center.
    b=center(0,1); angles=2*np.pi*np.arange(12)/12
    assert np.allclose([sum(np.cos(angles)*b[0]-np.sin(angles)*b[1]),sum(np.sin(angles)*b[0]+np.cos(angles)*b[1]),12*b[2]],0)
    count+=1
    a=s.symbols('a',real=True)
    for h in (-1,1):
        B=a*s.Matrix([1,s.I*h,0]); axial=s.I*B.cross(s.conjugate(B))
        assert axial==s.Matrix([0,0,2*h*a*a]) and B[2]==0
        count+=1
    print('PASS',count,'groups; central axial values normalized by mu0 I/(4pi):')
    for p,q in ((0,1),(1,3),(2,3),(5,12),(5,-12)):
        print(p,q,center(p,q)[2])


if __name__=='__main__': selftest()
