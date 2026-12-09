#!/usr/bin/env python3
"""Two-layer extension of check_sc_kk_reciprocal.py (1af9efb...).
Dimensionless transverse graph, selected scalar projection; no physical fit.
"""
import argparse, json
import numpy as np
from scipy.linalg import null_space
from scipy.integrate import solve_ivp


def graph(N,L):
    dims=(N,N,L); nodes=list(np.ndindex(dims)); ids={p:i for i,p in enumerate(nodes)}
    edges=[]; idx={}; rot=[]; axis=[]
    def step(p,k): return tuple(v+(j==k) for j,v in enumerate(p))
    for p in nodes:
        for k in range(3):
            q=step(p,k)
            if q not in ids: continue
            idx[p,k]=len(edges); edges.append((ids[p],ids[q])); axis.append(k)
            rot.append((-(p[1]-(N-1)/2) if k==0 else p[0]-(N-1)/2 if k==1 else 0)/2)
    t,h=np.array(edges).T; D=np.zeros((len(t),len(nodes))); D[np.arange(len(t)),t]=-1; D[np.arange(len(t)),h]=1
    faces=[]
    for p in nodes:
        for i in range(3):
            for j in range(i+1,3):
                keys=((p,i),(step(p,i),j),(step(p,j),i),(p,j))
                if all(k in idx for k in keys):
                    v=np.zeros(len(t)); v[[idx[k] for k in keys]]=[1,1,-1,-1]; faces.append(v)
    C=np.array(faces); assert np.max(abs(C@D))==0
    return nodes,t,h,D,C,np.array(rot),np.array(axis)


def run(alpha,Jz,g=.2,freq=4.,N=3,dx=.5,tol=1e-8):
    nodes,t,h,D,C,rot,axis=graph(N,len(alpha)); n=len(nodes); Q=null_space(D.T); R=C@Q; k=Q.shape[1]
    drive=Q.T@rot; drive/=np.linalg.norm(drive)
    Acoef=np.array([alpha[p[2]] for p in nodes]); J=np.where(axis==2,Jz,.4)
    x=np.arange(-32+dx,32,dx); l=len(x); w=np.exp(-x*x/2); w/=dx*w.sum(); damp=2*np.maximum((abs(x)-24)/8,0)**2; m=.2
    def gl(p,link):
        U=np.exp(-1j*link); d=U*p[h]-p[t]; den=abs(p)**2
        F=np.sum(Acoef*den+den**2/2)+np.dot(J,abs(d)**2)
        grad=(Acoef+den)*p; np.add.at(grad,t,-J*d); np.add.at(grad,h,J*np.conj(U)*d)
        j=2*J*np.real(np.conj(d)*(-1j*U*p[h])); return F,grad,j
    def unpack(z): return z[:n]+1j*z[n:2*n],z[2*n:2*n+k],z[2*n+k:2*n+2*k],z[2*n+2*k:2*n+2*k+l],z[2*n+2*k+l:-3]
    def calc(z,r):
        p,A,P,s,v=unpack(z); Z=np.exp(g*dx*(w@s)); B=R@A; E=P/Z
        F,grad,j=gl(p,Q@A+r*rot)
        H=F+.5*(P@E+Z*(B@B))+dx*.5*(v@v+m*m*(s@s)+np.sum(np.diff(np.r_[0,s,0])**2)/dx**2)
        source=-g/2*Z*(B@B-E@E)*w
        return H,grad,j,Z,B,E,source
    def rhs(t,z,b,pump):
        r=.12-b*.08*min(t/10,1); rd=-b*.008 if t<10 else 0.
        _,grad,j,Z,B,E,source=calc(z,r); p,A,P,s,v=unpack(z); f=pump*.6*np.cos(freq*t)*drive
        dp=-grad; dP=-Q.T@j-Z*R.T@B-.15*E+f
        lap=(np.r_[s[1:],0]-2*s+np.r_[0,s[:-1]])/dx**2
        dv=lap-m*m*s-damp*v+source
        return np.r_[dp.real,dp.imag,E,dP,v,dv,j@rot*rd,E@f,2*np.vdot(grad,grad).real+.15*(E@E)+dx*np.dot(damp,v*v)]
    # Check independent local vertex phases, including vertical edges.
    rng=np.random.default_rng(369); p=rng.normal(size=n)+1j*rng.normal(size=n); link=rng.normal(size=len(t)); chi=rng.normal(size=n)
    F,grad,j=gl(p,link); G,grad2,j2=gl(p*np.exp(1j*chi),link+D@chi)
    assert abs(F-G)<1e-10 and max(abs(grad2-grad*np.exp(1j*chi)))<1e-10 and max(abs(j-j2))<1e-10
    z=np.r_[np.ones(n),np.zeros(n+2*k+2*l+3)]
    def prep(t,z):
        dz=rhs(t,z,0,0); dz[-3-l:-3]-=unpack(z)[4]; return dz
    sol=solve_ivp(prep,(0,100),z,rtol=1e-9,atol=1e-11,max_step=.15); assert sol.success
    initial=sol.y[:,-1]; initial[-3:]=0; H0=calc(initial,.12)[0]; ts=np.linspace(0,20,401)
    out={}; waves={}; sources={}; ip=np.array([p[2] for p in nodes]); ix=np.argmin(abs(x-5))
    for b,pump in ((0,0),(1,0),(0,1),(1,1)):
        sol=solve_ivp(lambda t,z:rhs(t,z,b,pump),(0,20),initial,t_eval=ts,rtol=tol,atol=tol/100,max_step=.05); assert sol.success
        H=[]; src=[]; den=[]
        for tt,zz in zip(ts,sol.y.T):
            hh,_,_,Z,B,E,source=calc(zz,.12-b*.08*min(tt/10,1)); H.append(hh); src.append(Z*(B@B-E@E)); pp=unpack(zz)[0]; den.append([np.mean(abs(pp[ip==i])**2) for i in range(len(alpha))])
        Wb,Wr,L=sol.y[-3:]; err=max(abs(np.array(H)-H0-Wb-Wr+L)); assert err<2e-6,err
        q=sol.y[2*n+2*k:2*n+2*k+l]; wave=(q[ix+1]-q[ix-1])/(2*dx); wave-=wave[0]; waves[b,pump]=wave; sources[b,pump]=np.array(src)-src[0]
        key=f'{b}{pump}'; out[key]=dict(brake_work=float(Wb[-1]),rf_work=float(Wr[-1]),loss=float(L[-1]),energy_change=float(H[-1]-H0),ledger=float(err),gradient_peak=float(max(abs(wave))),gradient_mean=float(np.trapz(wave,ts)/20),source_peak=float(max(abs(sources[b,pump]))),density_initial=den[0],density_final=den[-1])
    inter=lambda a:a[1,1]-a[1,0]-a[0,1]+a[0,0]
    return dict(worlds=out,gradient_interaction=float(max(abs(inter(waves)))),source_interaction=float(max(abs(inter(sources)))),g=g,alpha=alpha,Jz=Jz,freq=freq,dx=dx,N=N)


def main():
    p=argparse.ArgumentParser(); p.add_argument('--receipt'); args=p.parse_args()
    cases={'composite':([-1.,.5],.2,.2,4.),'homogeneous':([-1.,-1.],.2,.2,4.),'normal':([.5,.5],.2,.2,4.),'uncoupled_material':([-1.,.5],0.,.2,4.),'zero_scalar':([-1.,.5],.2,0.,4.),'composite_detuned':([-1.,.5],.2,.2,2.)}
    out={}
    for key,(a,j,g,f) in cases.items():
        out[key]=run(a,j,g,f); print(key,'interaction',out[key]['gradient_interaction'],'peaks',[v['gradient_peak'] for v in out[key]['worlds'].values()],flush=True)
    assert all(v['gradient_peak']==0 for v in out['zero_scalar']['worlds'].values())
    out['composite_refined']=run([-1.,.5],.2,dx=.25,tol=1e-10)
    print('refined interaction',out['composite_refined']['gradient_interaction'],flush=True)
    result={'cases':out,'physical_calibration':False,'raw_experiment_replay':False}
    if args.receipt:
        with open(args.receipt,'w') as f: json.dump(result,f,indent=2); f.write('\n')

if __name__=='__main__':main()
