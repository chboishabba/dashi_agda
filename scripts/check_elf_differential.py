"""Diagnostic only: common/differential boundary work and unforced modal decay.
No lightning initiation, material control, or physical extraction model.
"""
import argparse,json
from pathlib import Path
import numpy as np
from elf_layer_ports import layer


def main():
    p=argparse.ArgumentParser();p.add_argument('profile',type=Path);p.add_argument('dispersion_receipt',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    table=np.loadtxt(a.profile,delimiter=',',skiprows=1);U=np.array([[1,1],[1,-1]])/np.sqrt(2);rng=np.random.default_rng(369);rows=[];checks=0;err=0.
    for kind in ('median','day','night'):
        for f in (7.83,14.3,33.8,76.):
            for l in (1,3,5):
                for step in (500.,250.):
                    Y=layer(table,kind,f,l,step)[0];H=(Y+Y.conj().T)/2;D=U.T@H@U
                    assert np.linalg.eigvalsh(D).min()>-1e-10
                    checks+=1
                    for _ in range(8):
                        x=rng.normal(size=2)+1j*rng.normal(size=2);e=U@x
                        p0=np.vdot(e,Y@e).real;p1=np.vdot(x,D@x).real
                        er=abs(p0-p1)/max(1.,abs(p0));err=max(err,er);assert er<1e-10;checks+=1
                    # Equal-norm boundary data, not same incident source or available power.
                    powers=[]
                    for e in U.T:
                        w=(e.conj()*(Y@e)).real;powers.append(w.tolist())
                    rows.append(dict(kind=kind,f=f,l=l,step=step,common_inward=powers[0],differential_inward=powers[1],cross_work=float(D[0,1].real)))
    # P0.31 real-axis Q estimates used solely for single-mode exponential approximation.
    d=json.loads(a.dispersion_receipt.read_text());modes=d['dispersion']['modes']['median'];decay=[]
    for i,(f,Q) in enumerate(zip(modes['f'],modes['local_Q']),1):
        tau=Q/(2*np.pi*f);decay.append(dict(l=i,f=f,Q=Q,energy_e_fold_s=tau,amplitude_e_fold_s=2*tau,energy_1pct_s=tau*np.log(100)))
    out=dict(scope='PASSIVE_PORT_DIAGNOSTIC_NOT_EARTH_CONTROL',checks=checks,max_relative_work_error=err,rows=rows,unforced_modal_decay=decay,physical_admission=False)
    a.out.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(dict(checks=checks,err=err,example=next(x for x in rows if x['kind']=='median' and x['f']==7.83 and x['l']==1 and x['step']==250),decay=decay),indent=2))
if __name__=='__main__':main()
