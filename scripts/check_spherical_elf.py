"""Spherical radial correction of P0.31 TM reference; no event calibration."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.constants import epsilon_0 as eps,mu_0 as mu,c
from scipy.optimize import root
from solar_earth_p0_elf_profile import column,solve,reference,R

def radial(f,s,col):
    z,dz,sigma,sigt=col; omega=2*np.pi*f
    lam=(omega*R/c*s)**2
    Y=sigma+1j*omega*eps; A=1j*omega*mu+lam/((R+z)**2*Y)
    gamma=np.sqrt(A*Y); Zc=gamma/Y; t=np.tanh(gamma*dz)
    # Local decaying upper closure, not exact outgoing spherical exterior.
    yt=sigt+1j*omega*eps; rt=R+z[-1]+dz/2
    Z=np.sqrt((1j*omega*mu+lam/(rt*rt*yt))*yt)/yt
    for i in range(len(z)-1,-1,-1): Z=(Z+Zc[i]*t[i])/(1+Z/Zc[i]*t[i])
    return Z

def spherical(f,col,guess):
    def fun(v):
        z=radial(f,complex(*v),col);return [z.real,z.imag]
    q=root(fun,[guess.real,guess.imag],tol=1e-10);s=complex(*q.x)
    if abs(radial(f,s,col))>1e-7 or s.real<=0 or s.imag>=0: raise ValueError((f,q.message,s))
    return s

def alpha(f,s):
    nu=np.sqrt(.25+(2*np.pi*f*R/c*s)**2)-.5
    return float(-20/np.log(10)*nu.imag/R*1e6)

def main():
    p=argparse.ArgumentParser();p.add_argument('profile',type=Path);p.add_argument('out',type=Path);a=p.parse_args();table=np.loadtxt(a.profile,delimiter=',',skiprows=1);rows=[]
    for kind,targets in [('median',(1.17,1.25)),('day',(1.31,1.38)),('night',(1.02,1.08))]:
        for step in (500.,250.,125.):
            col=column(table,kind,step)
            for f in (7.83,76.,82.):
                sp=solve(f,col);ss=spherical(f,col,sp);ap=alpha(f,sp);av=alpha(f,ss)
                target=None if f==7.83 else targets[0 if f==76 else 1]
                rows.append(dict(kind=kind,step=step,f=f,planar_alpha=ap,spherical_alpha=av,relative_slowness_change=abs(ss-sp)/abs(sp),target=target,relative_error=None if target is None else av/target-1,residual=abs(radial(f,ss,col))))
    print(json.dumps([x for x in rows if x['step']==125 and x['target'] is not None],indent=2))
    a.out.write_text(json.dumps(dict(scope='SPHERICAL_RADIAL_TM_LOCAL_TOP_CLOSURE_NOT_EVENT_CALIBRATION',rows=rows,physical_admission=False),indent=2)+'\n')
if __name__=='__main__':main()
