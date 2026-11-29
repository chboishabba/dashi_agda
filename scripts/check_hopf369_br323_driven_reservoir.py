"""BR323 finite driven three-port Maxwell/reservoir weld on BR321 geometry.

The three-port source u=kappa*y is a separately declared *model* reservoir,
not an authenticated BR241 material bath or physical exterior. Positive
reservoir energy and signed external forcing f(t) close the actual midpoint
energy ledger; full nonlinear Einstein-RMHD remains held.
"""
import argparse
import numpy as np
import check_hopf369_br321_harmonic_energy_ports as base


def run(n=5,steps=6,dt=.001,mode='manufactured',drive='oscillatory'):
    D,h,k,W,E,B=base.setup(n,mode)
    H=base.harmonic(n,D)
    mask=np.zeros((n,)*3,bool)
    for i in range(3):
        s=[slice(None)]*3;s[i]=0;mask[tuple(s)]=True
        s[i]=-1;mask[tuple(s)]=True
    E[mask]=0
    if mode=='manufactured':
        B=B+np.einsum('a,axyzi->xyzi',np.array([.08,-.05,.03]),H)
    y=np.array([.12,-.09,.07])
    eta,gamma,kappa,delta=.2,.08,.6,.15
    divergence=lambda b:sum(base.deriv(b[...,i],D,i) for i in range(3))
    energy=lambda e,b,z:.5*np.sum(W*k*np.sum(e*e+b*b,axis=-1))+.5*np.dot(z,z)
    port=lambda b:np.einsum('axyzi,xyzi->a',H,W[...,None]*k[...,None]*b)
    amplitude=lambda b:np.einsum('axyzi,xyzi->a',H,b)
    assert np.max(abs(divergence(B)))<1e-11
    def forcing(t):
        if drive=='zero':return np.zeros(3)
        return np.array([.045*np.cos(5*t),-.03*np.sin(7*t),.02*np.cos(3*t)])
    def rhs(e,b,z,t):
        de=base.curl(k[...,None]*b,D);de[mask]=0
        adj=base.adjoint_curl(W[...,None]*k[...,None]*b,D)
        edge=mask[...,None]*adj
        curl_rate=-eta*base.curl(edge,D)
        p=port(b)
        u=kappa*z
        db=-base.curl(k[...,None]*e,D)+curl_rate+np.einsum('a,axyzi->xyzi',u-gamma*p,H)
        dz=-kappa*p-delta*z+forcing(t)
        diss=eta*np.sum(edge**2)+gamma*np.dot(p,p)+delta*np.dot(z,z)
        work=np.dot(z,forcing(t))
        # The geometric material/reservoir interface is an exact signed
        # skew pair p dot u + z dot (-kappa p) = 0.
        exchange=np.dot(p,u)+np.dot(z,-kappa*p)
        assert abs(exchange)<1e-13
        assert np.max(abs(divergence(db)))<1e-10
        return de,db,dz,diss,work,p,u
    start=energy(E,B,y);initial_amplitude=amplitude(B).copy()
    total_diss=total_work=0.;max_div=np.max(abs(divergence(B)));worst=0.;maxiter=0
    amplitude_integral=np.zeros(3)
    for step in range(steps):
        tmid=(step+.5)*dt
        e0,b0,z0=E.copy(),B.copy(),y.copy()
        me,mb,mz=e0.copy(),b0.copy(),z0.copy()
        for it in range(80):
            de,db,dz,*_=rhs(me,mb,mz,tmid)
            ne=e0+dt*de/2;nb=b0+dt*db/2;nz=z0+dt*dz/2
            err=max(np.max(abs(ne-me)),np.max(abs(nb-mb)),np.max(abs(nz-mz)))
            me,mb,mz=ne,nb,nz
            if err<2e-14:break
        assert err<1e-11
        maxiter=max(maxiter,it+1)
        de,db,dz,diss,work,p,u=rhs(me,mb,mz,tmid)
        E=e0+dt*de;B=b0+dt*db;y=z0+dt*dz
        step_defect=energy(E,B,y)-energy(e0,b0,z0)+dt*(diss-work)
        assert abs(step_defect)<2e-10
        assert np.max(abs(E[mask]))==0
        amplitude_integral+=dt*(u-gamma*p)
        assert np.max(abs(amplitude(B)-amplitude(b0)-dt*(u-gamma*p)))<1e-10
        max_div=max(max_div,np.max(abs(divergence(B))))
        total_diss+=dt*diss;total_work+=dt*work
        worst=max(worst,abs(step_defect))
    defect=energy(E,B,y)+total_diss-total_work-start
    assert max_div<1e-10 and abs(defect)<2e-10
    assert np.max(abs(amplitude(B)-initial_amplitude-amplitude_integral))<1e-10
    assert total_diss>0
    assert (drive!='zero' or abs(total_work)<1e-15)
    assert (drive=='zero' or abs(total_work)>1e-8)
    print('BR323',mode,drive,n,'steps',steps,'initial energy',start,'final energy',energy(E,B,y),
          'signed external work',total_work,'positive dissipation',total_diss,
          'energy ledger defect',defect,'max divB',max_div,'largest step error',worst,
          'initial harmonic amplitudes',initial_amplitude.tolist(),
          'final harmonic amplitudes',amplitude(B).tolist(),
          'final reservoir',y.tolist(),'Picard iterations',maxiter,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=5)
    p.add_argument('--steps',type=int,default=6);p.add_argument('--dt',type=float,default=.001)
    p.add_argument('--mode',choices=('manufactured','original'),default='manufactured')
    p.add_argument('--drive',choices=('zero','oscillatory'),default='oscillatory')
    a=p.parse_args();run(a.n,a.steps,a.dt,a.mode,a.drive)
