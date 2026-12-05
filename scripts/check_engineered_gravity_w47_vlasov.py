#!/usr/bin/env python3
"""Neutral paired KK Vlasov scalar comparator; flat metric, quadratic vacuum only."""
import numpy as np
from scipy.integrate import solve_bvp, simpson, quad
from numpy.polynomial.legendre import leggauss

nodes, weights = leggauss(48)
xi=(nodes+1)/2; weights=weights/2
alpha=np.sqrt(2/3)

def run(f, mu, tol):
    w=.5; qe=.01*f
    def mass(q):
        exp=np.exp(alpha*q)
        b=1+np.expm1(alpha*q)/f
        assert np.min(b)>0
        k=w/b**2
        m=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+k)
        mp=-m*(1/np.sqrt(6)+alpha*exp/(f*b)*k/(1-w+k))
        return m,mp
    ec=mass(qe)[0]
    def moments(q):
        q=np.atleast_1d(q)
        m,mp=mass(q)
        pm=np.sqrt(np.maximum((ec-m)*(ec+m),0))
        p=pm[:,None]*xi
        en=np.sqrt(m[:,None]**2+p*p)
        # f_phase=(ec-en)_+, use a cancellation-resistant expression.
        dist=np.maximum((pm[:,None]**2-p*p)/(ec+en),0)
        measure=4*np.pi*pm[:,None]*weights*p*p*dist
        rho=np.sum(measure*en,axis=1)
        pressure=np.sum(measure*p*p/(3*en),axis=1)
        source=np.sum(measure*m[:,None]*mp[:,None]/en,axis=1)
        scale2=np.sum(measure*(3*p*p/en-p**4/en**3),axis=1)
        return rho,pressure,source,scale2
    # Solve on r in [0,1]; q and q' scaled by qe, unknown positive total pair density amplitude.
    r=np.linspace(0,1,151)
    y=np.vstack((1+(1+mu)*1.2*(1-r*r),-2*(1+mu)*1.2*r))
    # initial amplitude from the central source scale.
    C0=10*qe/abs(moments(np.array([y[0,0]*qe]))[2][0])
    def fun(r,y,p):
        C=np.exp(p[0]); src=moments(qe*y[0])[2]
        return np.vstack((y[1],mu**2*y[0]+C*src/qe))
    def bc(ya,yb,p):return np.array([ya[1],yb[0]-1,yb[1]+1+mu])
    sol=solve_bvp(fun,bc,r,y,p=[np.log(C0)],S=np.array([[0.,0.],[0.,-2.]]),tol=tol,max_nodes=20000)
    assert sol.success, sol.message
    r=np.linspace(0,1,2001); y=sol.sol(r); q=qe*y[0]; qp=qe*y[1]; C=np.exp(sol.p[0]); rho,p,src,scale2=(C*a for a in moments(q))
    assert np.min(q)>=qe*(1-1e-9) and np.max(qp)<1e-9
    assert abs(q[-1]-qe)<1e-10 and abs(qp[-1]+(1+mu)*qe)<1e-10
    # Scalar stress and energy, including exact decaying Yukawa exterior.
    Ekin=4*np.pi*simpson(r*r*rho,x=r)
    Ein=4*np.pi*simpson(r*r*(qp*qp+mu**2*q*q)/2,x=r)
    Eout=2*np.pi*qe**2*(1+mu)
    def exterior_trace(R):
        Q=qe*np.exp(-mu*(R-1))/R; Qp=-(mu+1/R)*Q
        return 4*np.pi*R*R*(-Qp*Qp/2-1.5*mu*mu*Q*Q)
    vir_in=4*np.pi*simpson(r*r*(3*p-qp*qp/2-1.5*mu*mu*q*q),x=r)
    vir_out=quad(exterior_trace,1,np.inf,epsabs=1e-13)[0]
    Etot=Ekin+Ein+Eout
    Ev=2*np.pi*simpson(r*r*mu**2*q*q,x=r)+np.pi*mu*qe**2
    Eg=Ein+Eout-Ev
    # Canonical dilation (r,p)->(a*r,p/a), q_a(r)=q(r/a).
    d1=Eg+3*Ev-4*np.pi*simpson(r*r*3*p,x=r)
    d2=4*np.pi*simpson(r*r*scale2,x=r)+6*Ev
    assert abs(d1)/Etot<2e-6 and d2>0
    # Leading tensor lapse sourced by complete conserved flat stress;
    # scalar exterior tail contributes negative active density -mu^2*q^2.
    tensor_edge=(Etot+2*np.pi*mu*qe**2)/(8*np.pi)
    scalar_edge=(1+mu)*qe/np.sqrt(6)
    # independent scalar equation via integrated radial flux and pressure Ward via derivative wrt q
    flux=simpson(r*r*(mu*mu*q+src),x=r)
    flux_err=abs(flux-qp[-1])/abs(qp[-1])
    idx=np.linspace(0,1900,20,dtype=int); eps=qe*1e-5
    pm=moments(q[idx]-eps)[1]; pp=moments(q[idx]+eps)[1]
    ward=np.max(np.abs(C*(pp-pm)/(2*eps)+src[idx]))/np.max(np.abs(src))
    vir_err=abs(vir_in+vir_out)/Etot
    assert flux_err<2e-6 and ward<1e-6 and vir_err<2e-6
    return dict(f=f,mu=mu,qcenter=q[0],qedge=qe,amplitude=C,energy=Etot,compactness=Etot/(4*np.pi),scalar_energy_fraction=(Ein+Eout)/Etot,flux_err=flux_err,ward_err=ward,virial_err=vir_err,scale_curvature_ratio=d2/Etot,scalar_tensor_edge_ratio=scalar_edge/tensor_edge,nodes=len(sol.x),bvp_residual=float(np.max(sol.rms_residuals)))

if __name__=='__main__':
    import json
    for f in (1.,.3,.1):
        for mu in (.2,1.):
            a=run(f,mu,1e-6); b=run(f,mu,1e-8)
            err=max(abs(a[key]-b[key])/abs(b[key]) for key in ('qcenter','energy','amplitude'))
            assert err<2e-5
            print(json.dumps(dict(b,refinement=err)),flush=True)
    print('PASS: six neutral paired scalar-Vlasov equilibria, refined BVP, pressure Ward and total virial')
