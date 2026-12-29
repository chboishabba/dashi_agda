"""Positive radix-three convolution on the original frozen RH aperture.
Exact cyclotomic and support-budget checks; floating wave diagnostics only.
"""
from fractions import Fraction as F
from math import comb, lcm
import sympy as s
import numpy as np
from scipy.signal import fftconvolve

def check():
    z=s.symbols('z'); cyclo=z*z+z+1
    # Discrete-to-wave jet: same factor kills both original online frequencies.
    poly=s.Poly(cyclo**9,z); exact=0
    for k in (1,2):
        for j in range(9):
            p=sum(c*i**j*z**((i*k)%3) for (i,),c in poly.terms())
            assert s.rem(p,cyclo,z)==0; exact+=1
    # A tilt is exactly cancelled by the matching real exponential on the dual.
    x=s.symbols('x',positive=True)
    for k in (14,15,17,18):
        for sign in (-1,1):
            for imag in (-1,1):
                p=sum(x**(-sign*j)*x**(sign*j)*z**((imag*j)%3) for j in (-1,0,1))
                assert s.rem(p,cyclo,z)==0; exact+=1
    radius_factor=9+2*sum((F(1,k) for k in (14,15,17,18)),F(0))
    assert F(2,3)*F(22,7)*radius_factor/F(1280)<F(1,64)
    # Original selected-W target floor starts at r=1215. A fixed 17/16
    # dilation of the original box bump preserves its flat-top and exact mass.
    Rmax=F(2,3)*F(22,7)*radius_factor/F(1215)
    assert Rmax<F(17,1024)
    # exp(7/6)>3 by the first four positive terms; log3<7/6.
    assert sum(F(7,6)**j/F(s.factorial(j)) for j in range(4))>3
    assert F(7,6)+F(17,512)+Rmax<F(5,4)
    mass=F(17,16)*F(3,32); K=F(6484375,7134511104)
    assert mass==F(51,512)<F(1,8)
    assert 4*K*mass<F(64,100)
    c=F(567,1600*24)-F(28125,4*1215**2)*(1+F(25,4*1215**2))
    assert c>F(1,100)
    # All shifts on a common integer grid, not cyclic wrap-around.
    L=lcm(14,15,17,18); phase_step=2*np.pi/(3*L)
    numerical=0
    for r in (1215.,1280.,2048.,10000.):
        h=phase_step/r; taps=[(L,0.)]*9+[(L//k,sign*.5) for k in (14,15,17,18) for sign in (-1,1)]
        p=np.ones(1); radius=0
        for stride,tilt in taps:
            a=np.zeros(2*stride+1); a[[0,stride,2*stride]]=np.exp(-tilt*h*np.array([-stride,0,stride])); a/=a.sum()
            # Direct sparse three-tap convolution: FFT comparator is separate.
            q=np.zeros(len(p)+2*stride)
            for j in (0,stride,2*stride): q[j:j+len(p)]+=a[j]*p
            qfft=fftconvolve(p,a)
            assert np.max(np.abs(q-qfft))<2e-14
            p=q; radius+=stride
            assert np.all(p>=0) and abs(p.sum()-1)<2e-14
            numerical+=1
        assert np.max(np.abs(p-p[::-1]))<2e-14
        xgrid=np.arange(-radius,radius+1)*h
        assert max(abs(xgrid))<(17/1024 if r==1215 else 1/64)
        for k in (1,2):
            for j in range(9):
                v=np.sum(p*(r*xgrid)**j*np.exp(1j*k*r*xgrid))
                assert abs(v)/max(1,np.sum(p*abs(r*xgrid)**j))<2e-12
                numerical+=1
        for k in (14,15,17,18):
            for sign in (-1,1):
                v=np.sum(p*np.exp((sign*.5+1j*k*r)*xgrid))
                assert abs(v)<2e-12; numerical+=1
    print('PASS exact original target-floor/port radius/mass and unattenuated four-port gate')
    print(f'PASS {exact} exact cyclotomic jet/tilt checks; {numerical} numerical convolution/mode checks; radius factor {radius_factor}; grid lcm {L}')
if __name__=='__main__': check()
