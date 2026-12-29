"""Geometry-first reverse identities and physical comparators, not an admitted device."""
import sympy as s
import numpy as np
from scipy.integrate import solve_ivp


def eq(x):
    assert s.simplify(s.factor(x))==0, x


def exact():
    r,M,L=s.symbols('r M L',positive=True)
    f=1-2*M/r-L*r*r/3
    er=s.diff(f,r,2)/2; et=s.diff(f,r)/(2*r)
    eq(r**3*(et-er)/3-M);eq(-er-2*et-L);eq(f-1-r*r*er)
    eq(s.diff(f,r)/2-r*et)
    # Static spherical proper-distance curvature -> orthonormal Einstein rows.
    A,B,E,C,D=s.symbols('A B E C D',real=True)
    eta=s.diag(-1,1,1,1);Ric=s.diag(E+2*A*B,-E+2*C,-A*B+C+D,-A*B+C+D)
    Ein=Ric-eta*s.trace(eta*Ric)/2
    want=s.diag(2*C+D,2*A*B-D,E+A*B-C,E+A*B-C)
    assert (Ein-want).applyfunc(s.simplify)==s.zeros(4)
    eq(E+2*A*B-(want[0,0]+want[1,1]+2*want[2,2])/2)
    # Jordan scalar geometry: positive Jordan kinetic coefficient limits coupling.
    F,Z,Fq=s.symbols('F Z Fq',positive=True)
    alpha2=(Fq/F)**2/(4*(Z/F+s.Rational(3,2)*(Fq/F)**2))
    eq(s.Rational(1,6)-alpha2-Z*F/(3*(2*Z*F+3*Fq**2)))
    # Thin spherical l=1 shell: exact interior uniform and exterior dipole.
    G,R,s0,s1=s.symbols('G R sigma0 sigma1',positive=True)
    x=s.symbols('x',positive=True);u=s.symbols('u',real=True)
    # Radial potential coefficients times cos(theta), plus monopole.
    vi=-4*s.pi*G*s1*x/3;vo=-4*s.pi*G*s1*R**3/(3*x*x)
    eq((vi-vo).subs(x,R));eq((vo.diff(x)-vi.diff(x)).subs(x,R)-4*s.pi*G*s1)
    eq(4*s.pi*R**2*s1-3*R**2*(-vi.diff(x))/G)
    a,b,g=s.symbols('a b g',positive=True)
    g1=g/(1-(a/b)**3);g2=-g1*(a/b)**3
    eq(g1+g2-g);eq(a**3*g1+b**3*g2)
    eq(3*(a*a*g1-b*b*g2)/G-3*g*a*a*(1+a/b)/(G*(1-(a/b)**3)))
    # G3 central original normalized tidal eigenvalues (relative acceleration convention).
    e,p=s.symbols('e p',positive=True)
    T=s.diag(208,208,-80)*e**2/(9*p*p)
    eq(s.trace(T)-112*e**2/(3*p*p));eq(5*T[0,0]+13*T[2,2]);eq(T[0,0]-T[1,1])
    # Signed compact-momentum port from original time receiver is independent.
    k,v=s.symbols('k v',real=True);slope=32*k*e*v/p**3
    eq(slope.subs(k,-k)+slope);eq(slope.subs(k,0))
    # Positive vertical norm means causal projection into the SAME pointwise horizontal metric.
    n,q=s.symbols('n q',positive=True);w,Av,u=s.symbols('w Av u',real=True)
    # Static optical cone: n^2 dt^2 = |dx|^2 + q(dy+A dx)^2.
    dt2=(u*u+q*(w+Av)**2)/n**2
    eq(n*n*dt2-u*u-q*(w+Av)**2)
    assert s.factor(n*n*dt2-u*u).is_nonnegative
    # Uniform held acceleration is not uniform curvature: linear lapse is flat.
    z,a=s.symbols('z a',real=True);N=1+a*z
    eq(s.diff(N,z,2)/N)
    eq(s.diff(N,z)/N-a/(1+a*z))
    print('PASS Kottler inverse, Einstein stress rows, conformal coupling, shell jumps, G3 signed receiver algebra')


def physical():
    G=6.67430e-11;c=299792458.;g=9.80665
    for target in (.001,.01,.1,1.):
        a=1.;b=2.;acc=target*g
        single=3*acc*a*a/G;dual=single*(1+a/b)/(1-(a/b)**3)
        print('target_g',target,'uniform cavity shell mass kg',single,'dipole-cancelled mass kg',dual,'rest-energy J',dual*c*c)
        assert dual>single
    # Conditional positive-Jordan-kinetic Planck-factor contrast; Einstein-frame
    # scalar gradient energy lower bound per unit area for planar width 1 m.
    for fraction in (.01,.1,.5):
        ratio=1/(1-fraction);dq=np.sqrt(1.5)*np.log(ratio)
        surface=c**4*dq*dq/(16*np.pi*G)
        print('local tensor factor reduction',fraction,'F ratio',ratio,'minimum canonical excursion',dq,'gradient J/m2 at width 1m',surface)
    # Numerically instantiate original G3 central geometry, no matter/energy normalization.
    # p=psi0=1/u'(infinity) with explicit donor tail bound.
    def tide(e):
        sol=solve_ivp(lambda r,y:[y[1],-16*e*e*y[0]/(3*(1+r*r)**4)],(0,32),(0.,1.),rtol=2e-12,atol=2e-14)
        assert sol.success
        n=sol.y[1,-1];tail=(8*e*e/9)/(1+32**2)**3
        assert 1-8*e*e/9-1e-10<=n<=1+1e-10 and n>tail
        return 208*e*e*n*n/9,tail
    from scipy.optimize import brentq
    # L=1 m geometric length, 1 m separation is only a tidal derivative scale,
    # not a finite baseline approximation across the full configuration.
    for scale in (1.,10.,100.):
        aim=g*scale**2/c**2
        e=brentq(lambda e:tide(e)[0]-aim,0.,.25,xtol=1e-20)
        t,tail=tide(e)
        np.testing.assert_allclose(t,aim,rtol=1e-9)
        print('G3 geometry length m',scale,'epsilon',e,'tidal stretch s^-2',t*c*c/scale**2,'axial s^-2',-5*t*c*c/(13*scale**2),'tail',tail)
    print('PASS physical-scale comparators and G3 central reverse roots (not physical source admission)')


if __name__=='__main__':
    exact();physical()
