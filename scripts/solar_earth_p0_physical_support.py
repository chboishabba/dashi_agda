"""Conditional physical-support audit on previously traced IGRF paths."""
import numpy as np
from scipy.constants import c, mu_0, elementary_charge, proton_mass

def audit(xyz,ds,B_mid,frequencies,RE=6371200.):
    xyz,ds,B_mid=map(lambda x:np.asarray(x,float),(xyz,ds,B_mid))
    if xyz.shape!=(len(ds)+1,3) or B_mid.shape!=(len(ds),3) or not np.isfinite(xyz).all() or not np.isfinite(ds).all() or not np.isfinite(B_mid).all() or min(ds)<=0:raise ValueError('geometry')
    r=np.linalg.norm((xyz[:-1]+xyz[1:])/2,axis=1);rnodes=np.linalg.norm(xyz,axis=1);L=max(rnodes);B=np.linalg.norm(B_mid,axis=1)*1e-9
    if min(B)<=0:raise ValueError('field')
    # Only cells with both endpoints above the source model's altitude floor.
    m=(np.minimum(rnodes[:-1],rnodes[1:])>=1+2e6/RE)&(1.5<=L<=4)
    # Dipole-equivalent latitude from radius, not validated magnetic-coordinate transform.
    inv=np.arccos(1/np.sqrt(L));lat=np.arccos(np.sqrt(np.clip(r/L,0,1)))
    # Published simplified Ozhogin 2012 climatology, valid only inside plasmapause.
    ne=1e6*10**(4.4693-.4903*L)*np.maximum(np.cos(np.pi*lat[m]/(2*inv)),1e-300)**(-.75) if m.any() else np.array([])
    length=ds*RE;fc=elementary_charge*B/(2*np.pi*proton_mass)
    t={};v={}
    for mass in (1,16):
        # Pure H+ and pure O+ sensitivity endpoints, not actual composition bounds.
        va=c/np.sqrt(1+mu_0*mass*proton_mass*ne*c*c/B[m]**2)
        t[str(mass)]=float(np.sum(length[m]/va));v[str(mass)]=[float(va.min()),float(va.max())] if len(va) else None
    return dict(apex_RE=float(L),length_m=float(length.sum()),sampled_field_min_T=float(B.min()),supported_length_m=float(length[m].sum()),supported_cells=int(m.sum()),cells=len(ds),reference_light_time_s=float(length.sum()/c),conditional_partial_time_s=t,conditional_speed_range_m_s=v,proton_gyro_min_Hz=float(fc.min()),oxygen_gyro_min_Hz=float(fc.min()/16),
                low_frequency_screen={str(f):[bool(f<=.1*fc.min()),bool(f<=.1*fc.min()/16)] for f in frequencies})
