"""Stratified planar TM Maxwell benchmark for spherical thin-cavity dispersion.
Profile: Nickolaenko, Galuk & Hayakawa (2016), Table 1, CC BY 4.0.
DOI 10.1186/s40064-016-1742-3. Not event-specific; no magnetospheric weld.
"""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.constants import epsilon_0 as eps,mu_0 as mu,c
from scipy.optimize import root,brentq
from numpy.polynomial.legendre import leggauss
R=6371200.

def reference(f):
    return 1.64-.1759*np.log(f)+.01791*np.log(f)**2-1j*5.49*.063*f**(-.36)

def column(table,kind,step,top=98000.):
    j={'median':1,'day':2,'night':3}[kind]; n=int(round(top/step)); dz=top/n
    z=(np.arange(n)+.5)*dz
    # Hold endpoints outside tabulated 2–98 km (explicit closure).
    sigma=10**np.interp(z/1000,table[:,0],table[:,j]);return z,dz,sigma,10**table[-1,j]

def impedance(f,s,col,ground=None,details=False):
    _,dz,sig,sigt=col; w=2*np.pi*f;k=w/c*s;Y=sig+1j*w*eps;A=1j*w*mu+k*k/Y
    gam=np.sqrt(A*Y);zc=gam/Y;t=np.tanh(gam*dz)
    yt=sigt+1j*w*eps; ztop=np.sqrt((1j*w*mu+k*k/yt)*yt)/yt
    Z=np.empty(len(Y)+1,complex);Z[-1]=ztop
    for i in range(len(Y)-1,-1,-1): Z[i]=(Z[i+1]+zc[i]*t[i])/(1+Z[i+1]/zc[i]*t[i])
    zg=0j if ground is None else -np.sqrt((1j*w*mu+k*k/(ground+1j*w*eps))*(ground+1j*w*eps))/(ground+1j*w*eps)
    return (Z,zg,Y,zc,gam,k) if details else Z[0]-zg

def solve(f,col,ground=None,guess=None):
    guess=reference(f) if guess is None else guess
    def fun(x):
        z=impedance(f,complex(*x),col,ground);return [z.real,z.imag]
    q=root(fun,[guess.real,guess.imag],tol=1e-10); s=complex(*q.x)
    if np.linalg.norm(fun(q.x))>1e-7 or s.real<=0 or s.imag>=0: raise ValueError((f,q.message,s,fun(q.x)))
    return s

def fields(f,s,col,ground=None):
    z,dz,sig,_=col;Z,zg,Y,zc,gam,k=impedance(f,s,col,ground,True)
    H=np.ones(len(Z),complex)
    for i in range(len(z)):
        u=gam[i]*dz; H[i+1]=H[i]/(np.cosh(u)+Z[i+1]/zc[i]*np.sinh(u))
    # independent volume quadrature from upper-face field solution
    ts,ws=leggauss(12);loss=0.;power=0.;hs=[];exs=[];ezs=[]
    for t,w in zip((ts+1)/2,ws/2):
        u=gam*dz*(1-t);ht=H[1:]*(np.cosh(u)+Z[1:]/zc*np.sinh(u));ex=H[1:]*(Z[1:]*np.cosh(u)+zc*np.sinh(u));ez=-1j*k*ht/Y
        loss+=w*dz*np.sum(sig*(abs(ex)**2+abs(ez)**2));power+=w*dz*np.sum((-ez*ht.conj()).real)
    u=gam*dz/2;ht=H[1:]*(np.cosh(u)+Z[1:]/zc*np.sinh(u));ex=H[1:]*(Z[1:]*np.cosh(u)+zc*np.sinh(u));ez=-1j*k*ht/Y
    upper=(Z[-1]*abs(H[-1])**2).real;lower=-Z[0].real;atten=-2*k.imag*power;res=atten-loss-upper-lower
    assert min(loss,upper,lower)>-1e-7 and abs(res)/max(abs(atten),1e-30)<1e-6
    return dict(altitude=z,H=ht,Ex=ex,Ez=ez,sigma=sig,loss=float(loss),horizontal_power=float(power),upper=float(upper),ground=float(lower),attenuation=float(atten),relative_ledger=float(abs(res)/abs(atten)))

def main():
    p=argparse.ArgumentParser();p.add_argument('profile',type=Path);p.add_argument('out',type=Path);a=p.parse_args();a.out.mkdir(exist_ok=True,parents=True);table=np.loadtxt(a.profile,delimiter=',',skiprows=1);assert np.array_equal(table[:,0],np.arange(2,99));rows=[];modes=[]
    for kind in ('median','day','night'):
        for step in (1000.,500.,250.):
            col=column(table,kind,step)
            for f in (5.,7.83,14.3,20.8,27.3,33.8,40.,76.,82.):
                s=solve(f,col);q=fields(f,s,col);nu=np.sqrt(.25+(2*np.pi*f*R/c*s)**2)-.5
                rows.append(dict(kind=kind,step=step,f=f,s=[s.real,s.imag],nu=[nu.real,nu.imag],alpha_db_per_1000km=float(-20/np.log(10)*nu.imag/R*1e6),**{k:v for k,v in q.items() if np.isscalar(v)}))
                if step==250 and f==7.83:np.savez_compressed(a.out/(kind+'.npz'),**q)
        col=column(table,kind,250.)
        def lam(f):return (2*np.pi*f*R/c*solve(f,col))**2
        for l in range(1,6):
            f=brentq(lambda f:lam(f).real-l*(l+1),3,45,xtol=1e-8);v=lam(f);d=(lam(f+.01).real-lam(f-.01).real)/.02;Q=f*d/(2*abs(v.imag));modes.append(dict(kind=kind,l=l,f=f,Q=Q))
    out=dict(scope='LITERATURE_PROFILE_PLANAR_TM_THIN_SPHERE_REFERENCE',rows=rows,modes=modes,physical_admission=False);(a.out/'receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(modes,indent=2));print('max ledger',max(x['relative_ledger'] for x in rows))
if __name__=='__main__':main()
