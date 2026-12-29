"""Passive finite stratified TM layer two-port; no assumed load or plasma continuation."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.constants import epsilon_0 as eps,mu_0 as mu
from scipy.linalg import solve_banded
from numpy.polynomial.legendre import leggauss
from solar_earth_p0_elf_profile import R

def layer(table,kind,f,l,step,low=60000.,high=98000.,spherical=False):
    # Spherical coordinates u=r E_t and v=r H_t, angular harmonics
    # orthonormal in solid angle; modal power Re(u* v) has SI watts.
    # Planar default retains the original per-area field coordinates.
    j={'median':1,'day':2,'night':3}[kind];n=int(round((high-low)/step));dz=(high-low)/n;z=low+(np.arange(n)+.5)*dz
    sigma=10**np.interp(z/1000,table[:,0],table[:,j]);omega=2*np.pi*f;k=np.sqrt(l*(l+1))/(R+z if spherical else R)
    Y=sigma+1j*omega*eps;A=1j*omega*mu+k*k/Y;gamma=np.sqrt(A*Y);u=gamma*dz;yc=gamma/A
    a=yc/np.tanh(u);b=-yc/np.sinh(u)
    L=a[0];C=b[0];D=a[0]
    for i in range(1,n):
        q=D+a[i];L,C,D=L-C*C/q,-C*b[i]/q,a[i]-b[i]*b[i]/q
    B=np.array([[L,C],[C,D]])
    return B,a,b,A,Y,gamma,dz,sigma,k

def verify(q,ports):
    B,a,b,A,Y,gamma,dz,sigma,k=q;n=len(a);E=np.empty(n+1,complex);E[[0,-1]]=ports
    band=np.zeros((3,n-1),complex);band[1]=a[:-1]+a[1:];band[0,1:]=b[1:-1];band[2,:-1]=b[1:-1]
    rhs=np.zeros(n-1,complex);rhs[0]-=b[0]*E[0];rhs[-1]-=b[-1]*E[-1];E[1:-1]=solve_banded((1,1),band,rhs)
    H0=a*E[:-1]+b*E[1:];H1=-b*E[:-1]-a*E[1:];ends=np.array([H0[0],-H1[-1]])
    loss=0.;nodes,weights=leggauss(16);u=gamma*dz
    for t,w in zip((nodes+1)/2,weights/2):
        et=(E[:-1]*np.sinh(u*(1-t))+E[1:]*np.sinh(u*t))/np.sinh(u)
        ht=(gamma/A)*(E[:-1]*np.cosh(u*(1-t))-E[1:]*np.cosh(u*t))/np.sinh(u)
        ez=-1j*k*ht/Y;loss+=w*dz*np.sum(sigma*(abs(et)**2+abs(ez)**2))
    work=np.vdot(ports,B@ports).real;err=abs(work-loss)/max(work,1e-300)
    assert np.linalg.eigvalsh((B+B.conj().T)/2).min()>-1e-10
    assert np.max(abs(ends-B@ports))<1e-8 and np.max(abs(H0[1:]-H1[:-1]))<1e-8
    assert err<1e-7
    return float(err)

def main():
    p=argparse.ArgumentParser();p.add_argument('profile',type=Path);p.add_argument('out',type=Path);args=p.parse_args();table=np.loadtxt(args.profile,delimiter=',',skiprows=1);rows=[];rng=np.random.default_rng(369)
    for kind in ('median','day','night'):
        for f in (7.83,14.3,33.8,76.):
            for l in (1,3,5):
                for step in (500.,250.):
                    q=layer(table,kind,f,l,step);B=q[0];err=max(verify(q,p) for p in [np.array([1.,0.]),np.array([0.,1.]),rng.normal(size=2)+1j*rng.normal(size=2)])
                    coupling=abs(B[0,1])/np.sqrt(abs(B[0,0]*B[1,1]));rows.append(dict(kind=kind,f=f,l=l,step=step,relative_ledger=err,normalized_mutual_admittance=float(coupling),admittance_real=B.real.tolist(),admittance_imag=B.imag.tolist()))
    out=dict(scope='FINITE_60_98KM_TM_REFERENCE_REAL_HORIZONTAL_WAVENUMBER',rows=rows,physical_admission=False);args.out.write_text(json.dumps(out,indent=2)+'\n');print('cases',len(rows),'ledger',max(r['relative_ledger'] for r in rows));print([r for r in rows if r['f']==7.83 and r['l']==1 and r['step']==250.])
if __name__=='__main__':main()
