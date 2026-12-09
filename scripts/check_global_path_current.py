"""Full causal-vector path deposition regression; prescribed flux, not material dynamics.

Run locally with original IGRF input and conductivity table. No physical admission.
"""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.sparse import diags
from scipy.sparse.linalg import splu
from scipy.constants import elementary_charge
from solar_earth_p0_causal_vector import assemble
from solar_earth_p0_integrated_trace import samples
from solar_earth_p0_path_current import chart,deposit
from solar_earth_p0_conservative_transport import step


def main():
    p=argparse.ArgumentParser()
    for name in ('input','profile','receipt'): p.add_argument(name,type=Path)
    a=p.parse_args();inp=json.loads(a.input.read_text());coeff=inp['coeffs'] if isinstance(inp,dict) else inp
    table=np.loadtxt(a.profile,delimiter=',',skiprows=1)
    base,n,rows,K=assemble(samples(coeff,3,12,24),table,3,1000.,material_cell=22)
    S,D,J=base;Nstate=S.shape[0];assert np.linalg.norm((J@K).data)<1e-10
    dirs=[]
    for lat,lon in ((20,0),(35,35),(45,80),(30,130),(25,190),(40,250),(32,310)):
        p,h=np.radians([lat,lon]);dirs.append(np.array([np.cos(p)*np.cos(h),np.cos(p)*np.sin(h),np.sin(p)]))
    vertices=[(t,x) for t in (0.,.4,1.) for x in dirs]
    edges=[(7*i+j,7*i+(j+1)%7) for i in range(3) for j in range(7)]+[(7*i+j,7*(i+1)+j) for i in range(2) for j in range(7)]
    L,G,C,_=chart(rows,3,vertices,edges,Nstate)
    scale=diags(1/np.sqrt(S.diagonal()));M=(scale@S@scale).tocsc();A=(scale@(J-D)@scale).tocsc()
    dt=.001;fac=splu((M-dt*A/2).tocsc());B=M+dt*A/2
    z=np.zeros(Nstate);N=np.full((len(vertices),3),1e10);P=np.zeros((len(vertices),3,3));U=np.full(len(vertices),1e-8)
    mass=np.array([1.,2.,3.])*1e-27;q=elementary_charge*np.array([-1.,1.,0.]);formation=np.zeros(3);elements=np.array([[1,0,1],[0,1,1]])
    rng=np.random.default_rng(369);receipts=[];other=np.zeros(K.shape[1])
    for i in range(8):
        # Fixed manufactured prescribed transfer, not obtained from fields.
        F=rng.uniform(-1e5,1e5,(len(edges),3))
        current,dq,err=deposit(L,G,C,K,F,q,dt)
        y=fac.solve(B@z-dt*(scale@current));mid=scale@((z+y)/2)
        # This is impressed-current work, not a paid species force update.
        work=dt*(mid@current);loss=dt*(mid@(D@mid));delta=.5*(y@(M@y)-z@(M@z))
        ew=abs(delta+loss+work)/max(abs(delta),abs(loss),abs(work),1e-300);assert ew<1e-8
        other-=dt*(K.T@(D@mid))
        tr=step(N,P,U,mass,q,formation,elements,G,F,np.zeros((3,0)),np.zeros((len(vertices),0)),np.zeros_like(P),np.zeros(len(vertices)))
        N,P,U=tr['N'],tr['P'],tr['U']
        # Compute deposited charge directly from signed inventory, not a fitted residual.
        material=C@(N@q);disp=K.T@(S@(scale@y))
        rg=np.linalg.norm(disp-material-other)/max(np.linalg.norm(disp),np.linalg.norm(material),np.linalg.norm(other),1e-300)
        # Inventory cancellation at the manufactured count scale is floating point.
        assert rg<1e-7
        receipts.append(dict(step=i,charge_error=err,weak_gauss_error=float(rg),field_work_error=float(ew),impressed_work=float(-work),unpaid_material_work=float(work),transport_energy_residual=float(tr['energy_residual'])))
        z=y
        a.receipt.write_text(json.dumps(dict(scope='GLOBAL_REFERENCE_IMPRESSED_PATH_NOT_SELF_CONSISTENT_MATERIAL',states=Nstate,rows=receipts,physical_admission=False,material_work_paid=False),indent=2)+'\n')
if __name__=='__main__': main()
