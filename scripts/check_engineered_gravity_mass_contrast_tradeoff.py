"""W29 coupled contrast, stability constrained reverse and dynamic DC guard.
Conditional fixed-order linear field subsystem; not physical material design.
"""
import numpy as np
import sympy as s
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from check_engineered_gravity_combined_frontier import kinetic, logder, shell
from check_engineered_gravity_screened_material_frontier import scalar_shell


def contrast(x, m, a=.5, ext=(0.,0.)):
    K=kinetic(x);Ki=np.linalg.inv(K);V=np.diag(np.square(m));I=np.array([1.,0.]);
    D0=np.diag([logder(k,a,True) for k in ext]);Dr=np.diag([logder(k,1.,True) for k in ext]);Dd=np.diag([logder(k,1.,False) for k in ext]);
    def rhs(r,y):
        u,p=y.reshape(2,2,2);return np.stack((Ki@p/r**2,(2*K+r*r*V)@u)).ravel()
    sol=solve_ivp(rhs,(a,1.),np.stack((np.eye(2),a*a*D0)).ravel(),rtol=2e-10,atol=2e-12)
    if not sol.success:raise ValueError('transfer')
    U,P=sol.y[:,-1].reshape(2,2,2);D=P-Dd@U
    if np.linalg.cond(D)>1e8:raise ValueError('ill-conditioned transfer')
    A=np.linalg.solve(D,(Dr-Dd)@I);S=U@A-I
    np.testing.assert_allclose(P@A,Dr@I+Dd@S,rtol=2e-8,atol=2e-8)
    from scipy.special import spherical_in
    bare=np.array([a if k==0 else spherical_in(1,k*a)/spherical_in(1,k) for k in ext])
    E=((U@A)@(P@A)-A@(a*a*D0@A))/2
    assert E>=-1e-12
    return A/bare,S,E


def reverse(target,margin=.1,a=.5,ext=(1e-7,0.)):
    # Fixed set of admissible normalized kinetic couplings. This is a sampled
    # frontier of bracketed roots, not a global minimum or a physical budget.
    xmax=(1-margin)/np.sqrt(margin);rows=[]
    for x in np.linspace(0,xmax,7):
        bare=contrast(x,(ext[0],0),a,ext)[0][0]
        if bare<target:continue
        m=brentq(lambda m:contrast(x,(m,0),a,ext)[0][0]-target,ext[0],8.)
        gain,S,E=contrast(x,(m,0),a,ext)
        rows.append((float(x),m,float(E),float(S[1]),float(gain[0])))
    return rows


def exact_dynamic():
    # A real zero-mean harmonic coordinate x(t)=Re(a exp(i wt)) has
    # <x^T K x>=a* K a/2, not a linear DC output. General rectification
    # requires a second derivative of the receiver AND mean-state response.
    H=s.Matrix([[4,-3],[-3,9]]);M=s.eye(2);D=s.eye(2)/10
    # Original effective P024 positive example; these K/M/D are declared
    # diagnostic matrices, not physical gravitational vertices.
    a=s.Matrix([1+s.I,2-s.I]);K=s.Matrix([[2,1],[1,-1]]);w=s.Integer(2)
    t=s.symbols('t',real=True);x=a.applyfunc(lambda z:s.re(z*s.exp(s.I*t)))
    avg=s.integrate((x.T*K*x)[0],(t,0,2*s.pi))/(2*s.pi)
    assert s.simplify(avg-(a.conjugate().T*K*a)[0]/2)==0
    assert all(s.integrate(z,(t,0,2*s.pi))==0 for z in x)
    E=(a.conjugate().T*(H+w*w*M)*a)[0]/4
    P=w*w*(a.conjugate().T*D*a)[0]/2
    assert s.simplify(E)>0 and s.simplify(P)>0
    print('PASS harmonic zero DC, quadratic mean, positive stored energy and dissipation')


def run():
    for x in (0.,1.,2.):
        for m in ((0.,0.),(.3,.2),(1.,0.)):
            a=contrast(x,m,ext=m);b=shell(x,m=m)
            for aa,bb in zip(a,b):np.testing.assert_allclose(aa,bb,atol=2e-8,rtol=2e-8)
    for m in (.3,1.,2.,4.):
        v=contrast(0.,(m,0.));g,S=scalar_shell(m)
        np.testing.assert_allclose([v[0][0],v[1][0]],[g,S],atol=2e-8)
        np.testing.assert_allclose([v[0][1],v[1][1]],0,atol=2e-8)
    # A mass penalty on the reference channel only can be isolated from the
    # scalar mass penalty. No general monotonicity claim from finite sampling.
    for m in (0.,.5,1.,2.,4.):
        print('reference-only mass',m,'gain',contrast(2.,(0.,m))[0].tolist(),flush=True)
    for x,m,E,S,g in reverse(.2):
        assert abs(g-.2)<1e-8
        print('reverse scalar .2 margin>=.1',x,m,E,S,flush=True)
    exact_dynamic()
    print('PASS W26 recovery, independent Bessel contrast, sampled reverse frontier, dynamic DC guard')

if __name__=='__main__':run()
