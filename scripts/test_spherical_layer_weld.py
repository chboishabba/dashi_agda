"""Physical-profile radial port composition; not a full Earth model."""
import json,sys
from pathlib import Path
import numpy as np
from elf_layer_ports import layer,verify


def main(profile):
    table=np.loadtxt(profile,delimiter=',',skiprows=1);rng=np.random.default_rng(369)
    count=0;err=0.;composition=0.;ledger=0.;refinement=0.
    for kind in ('median','day','night'):
        for f in (7.83,14.3,33.8,76.):
            for l in (1,3,5):
                prev=None
                for step in (500.,250.,125.):
                    q=layer(table,kind,f,l,step,spherical=True);B=q[0]
                    L=layer(table,kind,f,l,step,high=79000.,spherical=True)[0]
                    R=layer(table,kind,f,l,step,low=79000.,spherical=True)[0]
                    # The common interface state has one value of r E_t;
                    # the two inward r H_t currents sum to zero.
                    D=L[1,1]+R[0,0];C=np.array([L[0,1],R[1,0]])
                    whole=np.diag([L[0,0],R[1,1]])-np.outer(C,C)/D
                    e=float(np.linalg.norm(whole-B)/np.linalg.norm(B));composition=max(composition,e);assert e<1e-10;count+=1
                    for p in (np.array([1.,0.]),np.array([0.,1.]),rng.normal(size=2)+1j*rng.normal(size=2)):
                        err=max(err,verify(q,p));count+=1
                        middle=-(C@p)/D;a=np.array([p[0],middle]);b=np.array([middle,p[1]])
                        w=np.vdot(p,B@p).real;split=np.vdot(a,L@a).real+np.vdot(b,R@b).real
                        e=abs(w-split)/max(abs(w),1e-300);ledger=max(ledger,e);assert e<1e-8;count+=1
                    if prev is not None and step==125.:refinement=max(refinement,float(np.linalg.norm(B-prev)/np.linalg.norm(B)))
                    prev=B
    result=dict(scope='SPHERICAL_PROFILE_SI_MODAL_PORT_NOT_EVENT_CALIBRATION',checks=count,max_relative_composition_error=composition,max_relative_independent_loss_error=err,max_relative_split_work_error=ledger,max_250_to_125_matrix_change=refinement,physical_admission=False)
    print(json.dumps(result,indent=2))
    Path(__file__).with_name('spherical_layer_receipt.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main(sys.argv[1])
