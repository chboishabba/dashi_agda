#!/usr/bin/env python3
"""Wilson quadratic shared-link comparator; not interacting lattice gap evidence."""
import numpy as np
import sympy as S
from scipy.linalg import eigvalsh


def main():
    x, y, z = S.symbols('x y z', real=True)
    d = S.Matrix([x, y, z])
    D = S.Matrix([[-y, x, 0], [-z, 0, x], [0, -z, y]])
    assert D.T*D == (d.dot(d))*S.eye(3)-d*d.T
    assert D*d == S.zeros(3, 1)
    # chi-square(3) moments for the normalized radial excitation.
    M = lambda k: 2**k*S.rf(S.Rational(3, 2), k)
    assert M(1) == 3 and M(2)-9 == 6
    assert M(3)-9*M(2)+27*M(1)-27 == 24
    checks = 4
    for L in (4, 8, 16, 32):
        for p in np.ndindex(L, L, L):
            d = np.exp(2j*np.pi*np.array(p)/L)-1
            x,y,z=d
            D=np.array([[-y,x,0],[-z,0,x],[0,-z,y]])
            s2=np.vdot(d,d).real
            assert np.allclose(eigvalsh(D.conj().T@D), [0,s2,s2], atol=1e-12)
            checks += 1
    for sig in (0.01,0.1,1,2,4):
        for t in (0.2,1,3):
            a=0.5+t*sig**2/4
            gamma=np.sqrt(4*a*a-1)
            q=1/(2*a+gamma)
            assert np.isclose(-2*np.log(q),4*np.arcsinh(np.sqrt(t)*sig/2))
            assert np.isclose(sig**2/gamma,sig/np.sqrt(t*(1+t*sig**2/4)))
            checks+=2
    # Infinite-lattice quadratic local face covariance quadrature: fixed grid,
    # n well below the box size. This is a diagnostic, not a tail proof.
    L=128
    p=2*np.pi*np.fft.fftfreq(L)
    s=4*np.sin(p/2)**2
    ss=s[:,None,None]+s[None,:,None]+s[None,None,:]
    sig=np.sqrt(ss); gamma=sig*np.sqrt(1+ss/4)
    w=np.divide(s[:,None,None]+s[None,:,None],2*gamma,out=np.zeros_like(sig),where=gamma>0)
    eps=2*np.arcsinh(sig/2)
    vals=[]
    for n in (4,8,16):
        cov=np.mean(w*np.exp(-n*eps)); vals.append(6*cov**2)
        print('n',n,'face-square covariance',vals[-1],'n^8 times covariance',n**8*vals[-1])
    assert 0<vals[2]<vals[1]<vals[0]
    print('PASS',checks,'symbolic/momentum/Mehler checks; 3 local covariance diagnostics')

if __name__ == '__main__':
    main()
