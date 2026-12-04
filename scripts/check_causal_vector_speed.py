"""Reference characteristic-speed controls, not an actual plasma profile or light-cone proof."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.constants import c
from solar_earth_p0_causal_vector import flight_profile,tube_cell,run,RE
from solar_earth_p0_integrated_trace import samples


def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('profile',type=Path);p.add_argument('receipt',type=Path);a=p.parse_args()
    obj=json.loads(a.input.read_text());coeff=obj['coeffs'] if isinstance(obj,dict) else obj;table=np.loadtxt(a.profile,delimiter=',',skiprows=1)
    rows=samples(coeff,3,12,24);ds=np.array([r['ds'] for r in rows]);old=RE*2*np.pi*7.83;checks=0
    for invalid in (0.,-1.,old,np.inf,np.nan):
        for fn in (lambda:flight_profile(rows,invalid),lambda:tube_cell(1.,np.eye(2),invalid)):
            try: fn()
            except ValueError: checks+=1
            else: raise AssertionError('invalid speed admitted')
    speed=c*np.broadcast_to(np.linspace(.5,1.,ds.shape[1]),ds.shape);vs,tau=flight_profile(rows,speed)
    assert np.all(tau>=RE*ds/c);checks+=1
    rng=np.random.default_rng(369);worst=0.
    for d in (.01,.1,1.):
        for v in (c,c/2,c/10):
            X=rng.normal(size=(2,2));W=X.T@X+np.eye(2);S,D,J=tube_cell(d,W,v)
            C=S[:2,:2]+S[2:4,2:4];L=S[4:,4:];expected=(d*RE/v)**2*np.eye(2)
            err=np.linalg.norm(L@C-expected)/np.linalg.norm(expected);worst=max(worst,float(err));assert err<1e-12;checks+=1
            assert np.linalg.eigvalsh(S).min()>0 and np.linalg.eigvalsh(D).min()>=0 and np.array_equal(J,-J.T);checks+=1
    r=run(rows,table,3,1000.,speed);coarse=max(x['relative_trace_error'] for x in r['frequency'])
    # Preserve failed coarse 5% comparison; refine rather than loosen tolerance.
    fine_rows=samples(coeff,3,12,96);fine_ds=np.array([r['ds'] for r in fine_rows]);fine_speed=c*np.broadcast_to(np.linspace(.5,1.,fine_ds.shape[1]),fine_ds.shape)
    q=run(fine_rows,table,3,250.,fine_speed);fine=max(x['relative_trace_error'] for x in q['frequency'])
    assert fine<.05 and fine<coarse;checks+=1
    rec=dict(scope='REFERENCE_SPEED_GUARDS_AND_NONUNIFORM_PROFILE_NOT_PHYSICAL_ADMISSION',checks=checks,legacy_speed_m_s=old,legacy_ratio_to_c=old/c,max_characteristic_identity_error=worst,variable_reference=[r,q],coarse_5pct_pass=coarse<.05,fine_5pct_pass=fine<.05,physical_admission=False,strict_signal_front_certified=False)
    a.receipt.write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
if __name__=='__main__':main()
