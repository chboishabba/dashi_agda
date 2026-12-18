#!/usr/bin/env python3
"""Import-level P87 generated mixed-wave regression (finite Float64 nodes).
No marked lambda Taylor coefficients, directed intervals or continuum claim.
"""
import argparse
import json
import numpy as np
from check_ym_mixed_wave_generated import Mixed, t, CD

def run(depth):
    h=Mixed(depth);spaces={};k=np.zeros(4);rows=[]
    for p0,pol,amp in ((0.,1,1.),(.125,1,1.),(.125,1,2.),(.125,2,1.)):
        p=np.array([p0,0.,0.,0.]);q=t.zeros((4,3),dtype=CD);q[pol,2]=amp
        old=h.integrand(p,k,q)
        rec=[]
        new=h.integrand(p,k,q,bubble_spaces=spaces,bubble_receipts=rec)
        assert np.allclose([old[0],*old[1]],[new[0],*new[1]],rtol=1e-9,atol=1e-9)
        assert len(rec)==depth
        assert all(a['residual_after']<=a['threshold'] for a in rec)
        assert all(a['signed_factor']==(-.5 if a['shell']==depth-1 else -1.) for a in rec)
        haar=h.haar(p,q);total=new[0]+sum(new[1])+haar
        if depth==2 and p0==0.:assert abs(total+3.3770833333333385)<1e-8
        if amp==2.:
            assert all(not a['opened'] and not a['fallback'] for a in rec)
        row=dict(p=p0,polarization=pol,amplitude=amp,tadpole=new[0],haar=haar,
                 signed_debts=new[1],total=total,legacy_total=old[0]+sum(old[1])+haar,
                 blocks=rec)
        rows.append(row);print(json.dumps(row),flush=True)
    return rows

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--depth',type=int,default=2,choices=(1,2))
    a=ap.parse_args();run(a.depth)
    print('PASS import-level generated mixed-wave finite-node regression',flush=True)
