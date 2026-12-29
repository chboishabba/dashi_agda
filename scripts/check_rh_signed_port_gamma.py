"""Frozen-port Gamma/moment checks. Exact rational envelopes; numerical
Fourier/digamma diagnostics on synthetic smooth compact sources, not zeros.
"""
from fractions import Fraction as F
from math import comb, factorial, log, pi
import numpy as np
from scipy.integrate import quad
from scipy.special import digamma
from scipy.stats import irwinhall
import mpmath as mp

M=F(51,512); L=F(17,16); G=F(83,30)
def D(j):
    return M if j==0 else 4*L**(1-j)*256**(j-1)*factorial(j-1)**2

def C(j):
    return sum(comb(j,l)*D(l)*2**(2*(j-l)+1)*factorial(j-l) for l in range(j+1))

def check():
    # Actual widened port support is bounded away from the physical origin.
    assert F(1,2)-F(17,512)-F(17,1024)>F(2,5)
    assert sum(F(4,5)**k/factorial(k) for k in range(4))>2
    # e^(5/4)<4 by geometric tail, e^(5/8)<2 by square-root.
    x=F(5,4); assert sum(x**k/factorial(k) for k in range(8))+x**8/factorial(8)/(1-x/9)<4
    # Uniform derivative of the physical Gamma multiplier by geometric series.
    exact=0
    for j in range(9):
        for n in range(128):
            assert (n+1)**j<=factorial(j)*comb(n+j,j); exact+=1
    assert C(0)==F(51,256) and C(2)==F(271715,136)
    assert C(4)==F(19939122803272,4913)
    # For all four ports: factor from 1/4 times original 4 profile factor.
    # Even part of holomorphic transfer kills degree 9; Cauchy radius 1.
    # Conservative Cauchy bound uses 4*(4*pi/9)^9 < 4*(2)^9.
    K=4*32*2*G*M*4*2**9*F(4,3)
    # relative local target bound uses |a|^6<=1/64, r>=1215
    assert 100*K/(64*F(1215)**9)<F(1,10**18)
    # Actual frequency schedule: diagnostic of uniform complex transfer bound.
    mp.mp.dps=70
    modes=0
    for r in (1215,1280,2048,10000):
        r=mp.mpf(r); stages=[(2*mp.pi/(3*r),mp.mpf(0))]*9+[(2*mp.pi/(3*k*r),mp.mpf(b)/2) for k in (14,15,17,18) for b in (-1,1)]
        def mult(z):
            return mp.fprod((mp.exp((b-z)*h)+1+mp.exp((z-b)*h))/(mp.exp(b*h)+1+mp.exp(-b*h)) for h,b in stages)
        # A positive compact even synthetic probability base, scaled to actual mass.
        m=mp.mpf(M.numerator)/M.denominator
        def base(z): return m*mp.cosh(mp.log(2)*z)*(mp.sinh(z/256)/(z/256) if z else 1)**8
        def transform(z):return base(z)*mult(z)
        for k in (-2,-1,1,2):
            z0=1j*k*r
            for a in (mp.mpf('0.125'),mp.mpf('0.25'),mp.mpf('0.5')):
                for d in (a,a+mp.mpf('0.25')*1j):
                    bnd=m*mp.exp(mp.mpf('1.25')*abs(d.real))*(4*mp.pi*abs(d)/(9*r))**9
                    assert abs(transform(z0+d))<=bnd+mp.mpf('1e-65'); modes+=1
                even=(transform(z0+a)+transform(z0-a))/2
                cb=m*4*(2/r)**9*a**10/(1-a*a)
                assert abs(even)<=cb+mp.mpf('1e-65'); modes+=1
    # Direct Fourier/digamma identity on a smooth compact box spline.
    # Six boxes of halfwidth .03; support radius .18. Include a reflected
    # pair of tilted shifts (not a replacement for the actual port).
    a=.03; n=6; p=log(2); steps=[(.002,.5),(.002,-.5)]
    atoms=[(0.,1.)]
    for h,b in steps:
        z=sum(np.exp(-b*s) for s in (-h,0,h))
        atoms=[(x+s,w*np.exp(-b*s)/z) for x,w in atoms for s in (-h,0,h)]
    def H(v):
        return np.cos(p*v)*np.sinc(a*v/pi)**n*sum(w*np.cos(s*v) for s,w in atoms)
    def mu(v):return (digamma(.25+.5j*v).real-log(pi))/(2*pi)
    def gamma(u):return np.exp(-abs(u)/2)/(-np.expm1(-2*abs(u)))
    def physical(y):
        # Each signed lobe has half the probability mass; integrate over
        # spline parameter x in [0,n] (sum of independent Uniform[0,1]).
        return -sum(w/2*quad(lambda x: irwinhall.pdf(x,n)*gamma(sign*p+s+a*(2*x-n))*np.cos(y*(sign*p+s+a*(2*x-n))),0,n,points=list(range(1,n)),epsabs=2e-12)[0] for s,w in atoms for sign in (-1,1))
    diag=[]
    for y in (0.,1.,7.,31.,100.):
        # Integrate both wings together; tail |H|<=1/(a|v|)^6.
        spec=sum(quad(lambda v:H(v)*(mu(y+v)+mu(y-v)),x,x+20,epsabs=1e-12,epsrel=1e-10)[0] for x in range(0,6000,20))
        phys=physical(y)
        assert abs(spec-phys)<2e-8, (y,spec,phys)
        diag.append((y,spec,phys))
    print('PASS',exact,'exact binomial majorants;',modes,'70-digit mode/jet diagnostics;',len(diag),'Gamma Fourier diagnostics')
    print('C2',C(2),'C4',C(4),'cluster constant',K,'relative cap',float(100*K/(64*F(1215)**9)))
    print('gamma diagnostics',diag)
    return diag
if __name__=='__main__': check()
