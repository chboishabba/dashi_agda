"""Conditional local dispersion screen; no complete path solve."""
import argparse,json,hashlib
import numpy as np
from scipy.constants import c,mu_0,epsilon_0,elementary_charge as q,proton_mass as mp,electron_mass as me
from pathlib import Path
from solar_earth_p0_igrf_mapping import coefficients,field
from solar_earth_p0_integrated_trace import samples
from solar_earth_p0_vector_trace import RE

def audit(rows,g,h):
    Bs=[];Ns=[]
    for a in rows:
        xyz=a['xyz'];rn=np.linalg.norm(xyz,axis=1);L=max(rn);mid=(xyz[:-1]+xyz[1:])/2
        mask=(np.minimum(rn[:-1],rn[1:])>=1+2e6/RE)&(1.5<=L<=4)
        if not mask.any():continue
        r=np.linalg.norm(mid[mask],axis=1);inv=np.arccos(1/np.sqrt(L));lat=np.arccos(np.sqrt(np.clip(r/L,0,1)))
        # Same simplified coordinate proxy as physical_support, not event density.
        ne=1e6*10**(4.4693-.4903*L)*np.cos(np.pi*lat/(2*inv))**(-.75)
        B=np.array([np.linalg.norm(field(x,g,h))*1e-9 for x in mid[mask]])
        Bs.extend(B);Ns.extend(ne)
    B,n=np.array(Bs),np.array(Ns);out=[]
    for mass in (mp,16*mp):
        for f in (.01,.1,1.,3.,5.,7.83,10.,14.3,20.,26.,32.):
            w=2*np.pi*f;sgn=np.array([1.,-1.]);Oi=q*B/mass;Oe=-q*B/me
            # Collisionless neutral electron/ion pair. Sum analytically before
            # division to avoid cancellation of the low-frequency Hall terms.
            a=w+Oi[:,None]*sgn;b=w+Oe[:,None]*sgn
            near=(np.abs(a)<.01*w)|(np.abs(b)<.01*w)
            # n*q^2*(1/(m_i*a)+1/(m_e*b)) = n*q^2*w*(1/m_i+1/m_e)/(a*b).
            with np.errstate(divide='ignore',invalid='ignore'):
                n2=1-n[:,None]*q*q*(1/mass+1/me)/(epsilon_0*a*b)
            va=c/np.sqrt(1+mu_0*n*(mass+me)*c*c/B**2)
            valid=(n2>0)&~near
            ratio=np.sqrt(np.maximum(n2,0))*va[:,None]/c
            out.append(dict(ion_mass_ratio=mass/mp,f_Hz=f,evanescent=np.sum((n2<0)&~near,axis=0).tolist(),near_pole=np.sum(near,axis=0).tolist(),propagating=np.sum(valid,axis=0).tolist(),cutoff=np.sum((n2==0)&~near,axis=0).tolist(),median_k_over_ideal=[float(np.median(ratio[valid[:,j],j])) if valid[:,j].any() else None for j in range(2)]))
    return dict(scope='CONDITIONAL_LOCAL_COLD_PARALLEL_DISPERSION_NOT_PATH_TRANSMISSION',cells=len(B),paths=len(rows),rows=out,physical_admission=False)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    coeff=json.loads(a.input.read_text())['coeffs'];g,h=coefficients(coeff)
    rows=samples(coeff,12,48,96);out=audit(rows,g,h)
    out['input_sha256']=hashlib.sha256(a.input.read_bytes()).hexdigest()
    tmp=a.out.with_suffix('.tmp');tmp.write_text(json.dumps(out,indent=2,allow_nan=False)+'\n');tmp.replace(a.out)
