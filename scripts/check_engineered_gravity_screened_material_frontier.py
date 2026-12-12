"""W29: finite chameleon material contrast and local source-supported mass port.
Dimensionless sphere; conditional KK-coupled chameleon EFT, not 5D derivation.
"""
import math
import numpy as np
import sympy as s
from scipy.integrate import solve_bvp
from scipy.optimize import brentq
from scipy.special import spherical_in, spherical_kn

G=6.67430e-11
C=299792458.
MU0=1.25663706212e-6


def depression_cap(mu,eta,a=.5):
    if mu<=0 or eta<1 or not 0<a<1:raise ValueError('domain')
    return mu**2*(eta-1)*(1-a*a)/4


def tangent_loss_cap(mu,eta,a=.5,outer=5.):
    # Comparison with constant mass M plus d(log(3 i_1(z)/z))/d(z^2)<=1/10.
    cap=depression_cap(mu,eta,a)
    if cap>=1:return 1.
    return min(1.,mu**2*math.expm1(-3*math.log1p(-cap))*outer**2/10)


def segmented(mu,eta,a=.5,outer=5.):
    """Solve radial equilibrium in three segments; exterior finite Dirichlet.
    eta is the TOTAL source-coefficient ratio, not a magnetic field ratio.
    Continuity of field and radial derivative is enforced at material jumps.
    """
    if not 0<a<1<outer or mu<=0 or eta<1:raise ValueError('domain')
    left=np.array([0.,a,1.]);width=np.array([a,1-a,outer-1]);ratio=np.array([1.,eta,1.]);S=np.zeros((6,6));S[1,1]=-2
    def fun(t,y):
        r=left[:,None]+width[:,None]*t;u=y[::2];v=y[1::2]
        if np.any(u<=0):
            # Newton trial continuation, NOT the admitted equation for a nonpositive solution.
            u=np.maximum(u,1e-10)
        out=np.empty_like(y);out[::2]=width[:,None]*v
        out[1::2]=width[:,None]*(mu*mu/2*(ratio[:,None]-u**-2))
        out[3::2]-=2*width[1:,None]*v[1:]/r[1:]
        return out
    def bc(y0,y1):return np.r_[y0[1],y1[:2]-y0[2:4],y1[2:4]-y0[4:6],y1[4]-1]
    t=np.linspace(0,1,100);y=np.zeros((6,len(t)));y[::2]=1
    sol=solve_bvp(fun,bc,t,y,S=S,tol=1e-9,max_nodes=12000)
    if not sol.success:raise ValueError(('background',sol.message))
    t=np.linspace(0,1,1001);u=sol.sol(t)[::2];lo=float(u.min());hi=float(u.max());cap=depression_cap(mu,eta,a)
    assert lo>0 and hi<=1+1e-9 and 1-lo<=cap+1e-9
    # Linear l=1 tangent: delta phi=r*v(r)*cos(theta). v''+4 v'/r = V'' v.
    S1=S.copy();S1[1,1]=-4
    def tangent(t,y):
        r=left[:,None]+width[:,None]*t;v=y[::2];d=y[1::2];mass=mu**2/sol.sol(t)[::2]**3
        out=np.empty_like(y);out[::2]=width[:,None]*d;out[1::2]=width[:,None]*mass*v
        out[3::2]-=4*width[1:,None]*d[1:]/r[1:]
        return out
    # Same outer Dirichlet l=1 amplitude, not a scattering experiment at infinity.
    ref=solve_bvp(tangent,bc,t,np.tile(np.array([1.,0.])[:,None],(3,len(t))),S=S1,tol=1e-9,max_nodes=12000)
    if not ref.success:raise ValueError(('tangent',ref.message))
    # Uniform background regular v normalized to v(outer)=1.
    bare=mu*outer/(3*spherical_in(1,mu*outer))
    gain=float(ref.sol(0)[0]/bare)
    assert 0<gain<=1+1e-8
    loss_cap=tangent_loss_cap(mu,eta,a,outer)
    assert 1-gain<=loss_cap+1e-8
    return dict(mu=mu,eta=eta,cap=cap,min_phi=lo,max_inverse_length=mu/lo**1.5,bulk_equilibrium_inverse_length=mu*eta**.75,gain=gain,analytic_loss_cap=loss_cap)


def scalar_shell(m,a=.5,ext=0.):
    """Independent linear l=1 scalar mass contrast; core/exterior mass ext.
    Exact modified spherical Bessel matching, unit outer regular incidence.
    m is a shell inverse length in units 1/b; no microscopic admission.
    """
    def basis(k,r,reg):
        if k==0:return (r,1.) if reg else (r**-2,-2*r**-3)
        fn=spherical_in if reg else spherical_kn
        return fn(1,k*r),k*fn(1,k*r,derivative=True)
    c0=np.array(basis(ext,a,True))/basis(ext,1.,True)[0]
    ins=np.array(basis(ext,1.,True))/basis(ext,1.,True)[0]
    out=np.array(basis(ext,1.,False))/basis(ext,1.,False)[0]
    Ba=np.column_stack([basis(m,a,True),basis(m,a,False)])
    B1=np.column_stack([basis(m,1.,True),basis(m,1.,False)])
    # Unknown core gain, two shell coefficients, scattered exterior trace.
    A=np.block([[c0[:,None],-Ba,np.zeros((2,1))],[np.zeros((2,1)),B1,-out[:,None]]])
    rhs=np.r_[0.,0.,ins];v=np.linalg.solve(A,rhs)
    np.testing.assert_allclose(A@v,rhs,rtol=1e-9,atol=1e-10)
    return float(v[0]),float(v[3])


def exact():
    # Same positive material-dependent quadratic port; controller reaction retained.
    q,x,lam,K,J,dq,dx=s.symbols('q x lam K J dq dx',real=True)
    E=(K*x*x+lam*lam*x*x*q*q)/2-J*x
    assert s.expand(s.diff(E,x)-(K+lam*lam*q*q)*x+J)==0
    h=(s.Matrix([dq,dx]).T*s.hessian(E,(q,x))*s.Matrix([dq,dx]))[0]
    assert s.expand(h-lam*lam*(x*dq+2*q*dx)**2-(K-3*lam*lam*q*q)*dx*dx)==0
    # Chameleon donor potential and rescaling about environmental minimum.
    L,A,p=s.symbols('L A p',positive=True)
    V=L**5/p+A*p;root=s.sqrt(L**5/A)
    assert s.simplify(s.diff(V,p).subs(p,root))==0
    assert s.simplify(s.diff(V,p,2).subs(p,root)-2*A/root)==0
    # Supersolution of -Delta w=source in spherical shell, max at core.
    r,a,Q=s.symbols('r a Q',positive=True)
    w=Q*(s.Rational(1,2)-r*r/6-a**3/(3*r));outer=Q*(1-a**3)/(3*r)
    assert s.simplify(s.diff(w,r,2)+2*s.diff(w,r)/r+Q)==0
    assert s.simplify(w.subs(r,a)-Q*(1-a*a)/2)==0
    assert s.simplify(s.diff(w,r).subs(r,a))==0
    assert s.simplify(w.subs(r,1)-outer.subs(r,1))==0
    assert s.simplify(s.diff(w,r).subs(r,1)-s.diff(outer,r).subs(r,1))==0
    print('PASS exact material reaction/Hessian, chameleon minimum and finite shell Poisson majorant')


def run():
    exact()
    for mu,eta in ((.1,1.),(.1,10.),(.1,100.),(.01,1e4),(1e-7,1e8),(1e-7,1e10)):
        row=segmented(mu,eta);print(row,flush=True)
        if eta==1:assert abs(row['gain']-1)<1e-8
    assert abs(scalar_shell(0.)[0]-1)<1e-12
    for ext in (0.,1e-7,.1):
        assert abs(scalar_shell(ext,ext=ext)[0]-1)<1e-8
    for target in (.9,.6,.2):
        m=brentq(lambda m:scalar_shell(m)[0]-target,0.,12.)
        gain,scatter=scalar_shell(m);assert abs(gain-target)<1e-10
        # Minimal fixed-B KK donor inverse length squared=24 pi G B^2/(mu0 c^4).
        B=m*math.sqrt(MU0*C**4/(24*math.pi*G))
        energy_density=B*B/(2*MU0)
        # Chameleon contrast needed even to make this mass available anywhere.
        mu=1e-7;required_psi=(mu/m)**(2/3);eta_min=1+4*(1-required_psi)/(mu**2*(1-.5**2))
        print('target',target,'mass_at_1m',m,'scatter',scatter,'minimal_KK_B_T',B,'magnetic_J_m3',energy_density,'chameleon_eta_necessary',eta_min,flush=True)
    print('PASS finite background and tangent, local scalar contrast, reverse physical thresholds (conditional)')

if __name__=='__main__':run()
