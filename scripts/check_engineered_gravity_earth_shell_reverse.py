"""Fixed external uniform Earth scalar source; local spherical l=1 shell.
Conditional linear model; no Earth backreaction, dynamic support or material calibration.
"""
import math
from scipy.optimize import brentq
from check_engineered_gravity_combined_frontier import shell

R=6371000.
G=6.67430e-11
G0=9.80665


def factor(z):
    if z<1e-3:return 1-2*z*z/5+z**3/3-6*z**4/35
    return 3*(1+z)*(z-1+(z+1)*math.exp(-2*z))/(2*z**3)


def reverse(length,b,q,a=.5,max_coupling=100.):
    # Bare tensor g0, scalar ratio at the surface. Local shell centre is near
    # that surface but the Earth source must lie outside the whole shell.
    if min(length,b,q)<=0:raise ValueError('positive geometry and reduction required')
    alpha=factor(R/length)/3
    target=1-q*(1+alpha)/alpha
    if target<=0:return dict(status='INCIDENT_PORT_INSUFFICIENT',alpha=alpha)
    m=(b/length,0.)
    fn=lambda x:shell(x,a,m)[0][0]-target
    # Bracketed example only; failure is not a global exclusion.
    if fn(max_coupling)>0:return dict(status='NO_BRACKET',alpha=alpha,target=target)
    x=brentq(fn,0,max_coupling);gain,S,E=shell(x,a,m)
    margin=2/(2+x*x+x*math.sqrt(x*x+4))
    # Canonical dimensionless fields, small b/length, l=1 coefficient of cos theta.
    # Absolute shell field energy, not incremental device work or total energy.
    scale=(b**3*(alpha*G0)**2/G)
    return dict(status='CONDITIONAL_ROOT',alpha=alpha,target=target,coupling=x,
                margin=margin,scatter=S.tolist(),normalized_energy=E,
                small_mass_shell_field_energy_J=scale*E)


def run():
    for length in (1e6,1.5e6,1e7,1e8):
        row=reverse(length,1.,.1);print(length,row,flush=True)
        if length==1e6:assert row['status']=='INCIDENT_PORT_INSUFFICIENT'
        else:assert row['status']=='CONDITIONAL_ROOT' and row['margin']>0
    print('PASS conditional Earth incident and massive shell reverse thresholds')

if __name__=='__main__':run()
