"""BR313 finite-time implicit-midpoint energy ledger using BR312 source.
Frozen variable conformal coefficients, characteristic Maxwell SAT.
No nonlinear Einstein-RMHD trajectory or continuum stability theorem.
"""
import argparse
import numpy as np
import check_hopf369_br312_conformal_adm_sbp as em

def run(n,mode,steps,dt):
    D,h,k,W,E,B=em.setup(n,mode)
    en0=em.energy(k,W,E,B);loss=0.;worst=0.;maxiter=0
    for _ in range(steps):
        oldE=E.copy();oldB=B.copy()
        midE=oldE.copy();midB=oldB.copy()
        for it in range(120):
            dE,dB,*_=em.rhs(D,h,k,midE,midB)
            nextE=oldE+dt*dE/2
            nextB=oldB+dt*dB/2
            residual=max(np.max(abs(midE-nextE)),np.max(abs(midB-nextB)))
            midE,midB=nextE,nextB
            if residual<2e-14:break
        assert residual<1e-12
        maxiter=max(maxiter,it+1)
        dE,dB,flux,inc,out,*_=em.rhs(D,h,k,midE,midB)
        E=oldE+dt*dE;B=oldB+dt*dB
        midpoint_defect=max(np.max(abs(midE-(oldE+E)/2)),
                            np.max(abs(midB-(oldB+B)/2)))
        assert midpoint_defect<5e-13
        before=em.energy(k,W,oldE,oldB)
        after=em.energy(k,W,E,B)
        err=abs(after-before+dt*(inc+out))
        worst=max(worst,err)
        assert err<2e-10 and after<=before+1e-10
        loss+=dt*(inc+out)
    divB=np.max(abs(sum(em.derivative(B[...,i],D,i) for i in range(3))))
    total=abs(em.energy(k,W,E,B)+loss-en0)
    print('BR313',mode,n,'steps',steps,'dt',dt,'initial_energy',en0,
          'final_energy',em.energy(k,W,E,B),'boundary_dissipation',loss,
          'ledger_defect',total,'max_step_defect',worst,'iterations',maxiter,
          'retained_magnetic_divergence',divB,flush=True)
    assert total<2e-9
    # Divergence is deliberately not asserted zero after SAT: its independent
    # constraint-compatible boundary treatment is an unpaid G4 endpoint.
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=7)
    p.add_argument('--mode',choices=('manufactured','original'),default='manufactured')
    p.add_argument('--steps',type=int,default=6)
    p.add_argument('--dt',type=float,default=.002)
    a=p.parse_args();run(a.n,a.mode,a.steps,a.dt)
