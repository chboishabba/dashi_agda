"""W34: complete conserved stress-only mean metric and original G3 energy check.
Flat-background linearized gravity; prescribed support, not an RMHD action solution.
"""
import sympy as s
import math
import numpy as np
from scipy.integrate import quad

G=6.67430e-11
c=299792458.
g=9.80665
mu0=1.25663706212e-6


def exact():
    x,y,z=s.symbols('x y z', real=True); X=(x,y,z)
    f=(1-x*x-y*y-z*z)**4
    Q=s.diag(-s.Rational(1,2),-s.Rational(1,2),1)
    H=s.hessian(f,X)
    S=s.Matrix(3,3,lambda i,j:sum(s.LeviCivita(i,k,l)*s.LeviCivita(j,m,n)*Q[l,n]*H[k,m] for k in range(3) for l in range(3) for m in range(3) for n in range(3)))
    assert S==S.T
    assert all(s.expand(sum(s.diff(S[i,j],X[i]) for i in range(3)))==0 for j in range(3))
    assert s.expand(s.trace(S)+s.trace(Q*H))==0
    assert S.subs({x:0,y:0,z:0})==8*Q
    r=s.symbols('r',positive=True)
    I=s.integrate(4*s.pi*r*r*(1-r*r)**4,(r,0,1))
    # Every first stress moment is zero by inversion parity in this fixture.
    assert S.subs({x:-x,y:-y,z:-z},simultaneous=True)==S
    u=s.symbols('u',real=True)
    hr=8*(1-u)**2*(7*u-1);ht=-8*(1-u)**3
    assert s.diff(hr,u).subs(u,s.Rational(3,7))==0
    assert hr.subs(u,s.Rational(3,7))==s.Rational(256,49)
    # Leading original G3 ADM equals integrated geometric KK magnetic energy.
    e=s.symbols('e',positive=True)
    assert s.integrate(4*s.pi*r*r*64/(1+r*r)**4,(r,0,s.oo))==8*s.pi**2
    assert s.simplify(8*s.pi**2*e**2/(32*s.pi)-s.pi*e**2/4)==0
    # Source moment and exterior harmonic derivative, axial observer.
    qh=s.trace(Q*s.hessian(1/s.sqrt(x*x+y*y+z*z),X))
    assert s.simplify(qh.subs({x:0,y:0,z:r})-3/r**3)==0
    assert s.simplify(-s.diff(3/r**3,r)-9/r**4)==0
    print('PASS symbolic compact stress Ward, trace, Hopf magnetic normalization and exterior inverse; I=',I,flush=True)
    return float(I)


def numeric(I):
    # Direct volume integral of trace S on symmetry axis vs exterior solution.
    # Integrate f Hessian trace using polar cos(theta); compact support radius 1.
    for R in (1.2,2.,5.):
        def angular(r):
            return quad(lambda u:-48*r*r*(1-r*r)**2*(3*u*u-1)/2 / math.sqrt(R*R+r*r-2*R*r*u),-1,1,epsabs=1e-11)[0]*2*math.pi*r*r
        direct=quad(angular,0,1,epsabs=1e-10)[0]
        np.testing.assert_allclose(direct,-3*I/R**3,rtol=1e-9,atol=1e-11)
        # Periodic source: retardation phase depends on point, but full-cycle mean is 1/2.
        clock=2*np.pi*np.arange(128)/128
        for lag in (0.,.4,2.8,11.):np.testing.assert_allclose(np.mean(np.cos(clock-lag)**2),.5,atol=1e-15)
        print('exterior radius ratio',R,'trace potential integral',direct,flush=True)
    # DEC-sufficient stress norm bound 16*s0. Full energy density is constant in ball.
    # Mean of cos^2 pump: effective mean s0/2, no actual material work law assumed.
    for radius,dist in ((1.,2.),(.1,.2),(1.,5.)):
        mass=16*(4*math.pi/3)*radius**3*g*dist**4/(4.5*G*I*radius**5)
        # M is total mass required for 1g mean *change* using this sufficient budget,
        # not a lower bound over all sources. Overall monopole remains attractive.
        ratio=4.5*I/(16*4*math.pi/3)*(radius/dist)**2
        assert ratio<1
        print('stress-only 1g mean correction R,d,mass,energy,ratio',radius,dist,mass,mass*c*c,ratio,flush=True)
    # At fixed tensor Newton normalization, central physical energy density
    # of the original circle-invariant Hopf connection at leading order.
    eps=math.sqrt(9*g/(208*c*c))
    bgeom=8*eps
    energy=c**4*bgeom*bgeom/(32*math.pi*G)
    equivalent=math.sqrt(2*mu0*energy)
    print('G3 central geometric curl m^-1, energy J/m3, equal-energy Maxwell B T',bgeom,energy,equivalent,flush=True)
    print('PASS direct exterior quadrature, mean retardation and conditional energy comparison',flush=True)

if __name__=='__main__':numeric(exact())
