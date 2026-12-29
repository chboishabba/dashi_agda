#!/usr/bin/env python3
"""W80 graph tangent and reciprocal conformal material comparator; normalized only."""
import argparse, json, hashlib
from pathlib import Path
import numpy as np
from scipy.linalg import null_space, block_diag, eigvals, solve
from scipy.optimize import minimize
from check_engineered_gravity_w80_bilayer import graph


def model(alpha, geo=.2, mat=0., N=3, dx=.5):
    nodes,t,h,D,C,rot,axis=graph(N,2); n=len(nodes); Q=null_space(D.T); R=C@Q; k=Q.shape[1]
    x=np.arange(-16+dx,16,dx); l=len(x); w=np.exp(-x*x/2); w/=dx*w.sum()
    # Scalar coordinates are sqrt(dx)*s; layer samples are normalized averages.
    ws=np.array([np.exp(-(x-z)**2/2) for z in (-.5,.5)]); ws/=dx*ws.sum(axis=1)[:,None]
    W=ws*np.sqrt(dx); w=w*np.sqrt(dx)
    ip=np.array([p[2] for p in nodes]); a=np.array(alpha)[ip]; J=np.where(axis==2,.2,.4)
    V=W[ip]; Ve=(V[t]+V[h])/2
    S=np.diag(np.full(l,.2**2+2/dx**2))+np.diag(np.full(l-1,-1/dx**2),1)+np.diag(np.full(l-1,-1/dx**2),-1)
    damp=2*np.maximum((abs(x)-12)/4,0)**2
    b=np.r_[np.zeros(2*n),Q.T@rot,np.zeros(l)]; b/=np.linalg.norm(b)
    def energy_grad(y):
        p=y[:n]+1j*y[n:2*n]; A=y[2*n:2*n+k]; q=y[-l:]; Z=np.exp(geo*w@q)
        # Fixed coordinate GL field, frozen Jordan coefficients. Explicit unit rest
        # reference per site: A^1 rest, A^4 local GL density, A^2 gradient.
        F=a*abs(p)**2+abs(p)**4/2; av=np.exp(-mat*(V@q)); ae=np.exp(-mat*(Ve@q))
        U=np.exp(-1j*(Q@A+.12*rot)); d=U*p[h]-p[t]; B=R@A
        ge=J*ae**2; gp=av**4*(a+abs(p)**2)*p
        np.add.at(gp,t,-ge*d); np.add.at(gp,h,ge*np.conj(U)*d)
        je=2*ge*np.real(np.conj(d)*(-1j*U*p[h])); L=ge*abs(d)**2
        E=np.sum(av+av**4*F)+sum(L)+Z*(B@B)/2+q@S@q/2
        gq=S@q+geo*Z*(B@B)*w/2-mat*(V.T@(av+4*av**4*F)+2*Ve.T@L)
        return E,np.r_[2*gp.real,2*gp.imag,Q.T@je+Z*R.T@B,gq]
    # Normal equilibrium exactly psi=0 branch; others use positive real initial order.
    p0=np.sqrt(np.maximum(-a,.01)) if min(alpha)<0 else np.zeros(n)
    y0=np.r_[p0,np.zeros(n+k+l)]
    sol=minimize(energy_grad,y0,jac=True,method='L-BFGS-B',options={'gtol':1e-11,'ftol':1e-15,'maxiter':2000,'maxcor':30})
    y=sol.x
    # Polish projected stationary root by Newton; global phase omitted.
    def basis(y):
        ph=np.r_[-y[n:2*n],y[:n]]
        return block_diag(null_space(ph[None,:]) if np.linalg.norm(ph)>1e-6 else np.eye(2*n),np.eye(k+l))
    def hessian(y,hstep=2e-5):
        eye=np.eye(len(y))*hstep
        H=np.column_stack([(energy_grad(y+d)[1]-energy_grad(y-d)[1])/(2*hstep) for d in eye]); return (H+H.T)/2
    for _ in range(4):
        U=basis(y); H=hessian(y); dy=U@solve(U.T@H@U,-U.T@energy_grad(y)[1],assume_a='sym'); y+=dy
        if np.linalg.norm(dy)<1e-10:break
    U=basis(y); H=hessian(y); Hp=U.T@H@U; nv=U.shape[1]-k-l; q=y[-l:]; Z=np.exp(geo*w@q)
    grad=float(np.linalg.norm(energy_grad(y)[1])); assert grad<1e-7,grad
    margin=float(np.linalg.eigvalsh(Hp)[0]); assert margin>1e-5,margin
    # Reflection maps oriented edges, including reversed vertical links.
    ids={p:i for i,p in enumerate(nodes)}; rp=np.array([ids[(i,j,1-z)] for i,j,z in nodes]); Pn=np.eye(n)[rp]
    Pe=np.zeros((len(t),len(t))); edges={(int(i),int(j)):e for e,(i,j) in enumerate(zip(t,h))}
    for e,(i,j) in enumerate(zip(t,h)):
        ij=(int(rp[i]),int(rp[j])); ee=edges.get(ij)
        if ee is not None:Pe[e,ee]=1
        else:Pe[e,edges[ij[::-1]]]=-1
    assert np.max(abs(Pe@D-D@Pn))==0
    T=block_diag(Pn,Pn,Q.T@Pe@Q,np.eye(l)[::-1]); assert np.linalg.norm(T@T-np.eye(len(y)))<1e-10
    assert np.linalg.norm(T@b-b)<1e-10
    plus=(np.eye(len(y))+T)/2; minus=(np.eye(len(y))-T)/2
    cross=float(np.linalg.norm(plus@H@minus,2)); comm=float(np.linalg.norm(H@T-T@H,2))
    if alpha[0]==alpha[1]:assert cross<1e-6,(alpha,cross)
    M=np.r_[np.zeros(nv),np.full(k,Z),np.ones(l)]; damping=np.r_[np.full(nv,2.),np.full(k,.15),damp]
    bp=U.T@b; m=len(M); j0=nv; j1=nv+k
    # First order linearization in canonical momenta, GL overdamped.
    L=np.zeros((m+k+l,m+k+l)); L[:nv,:m]=-Hp[:nv]/2
    L[nv:m,m:]=np.diag(1/M[nv:]); L[m:,:m]=-Hp[nv:]; L[m:,m:]=-np.diag(damping[nv:]/M[nv:])
    poles=eigvals(L); assert max(poles.real)<1e-7
    ix=int(np.argmin(abs(x-5))); im=l-1-ix
    rr=np.zeros(len(y)); rr[-l+ix+1]=1/(2*dx**1.5);rr[-l+ix-1]=-1/(2*dx**1.5)
    rr2=np.zeros(len(y));rr2[-l+im+1]=1/(2*dx**1.5);rr2[-l+im-1]=-1/(2*dx**1.5)
    # Full nonlinear vector field in local phase slice, canonical momentum.
    def field(z):
        yy=y+U@z[:m]; pp=z[m:]; zz=np.exp(geo*w@yy[-l:]); E=pp[:k]/zz
        gg=U.T@energy_grad(yy)[1]; gg[-l:]-=geo*w*(pp[:k]@E)/2
        return np.r_[-gg[:nv]/2,E,pp[k:],-gg[j0:j1]-.15*E,-gg[j1:]-damp*pp[k:]]
    drive=np.r_[np.zeros(m),bp[nv:]]
    # Check actual Jacobian on deterministic direction (including variable Z).
    rng=np.random.default_rng(369); v=rng.normal(size=len(L));v/=np.linalg.norm(v)
    jacerr=np.linalg.norm((field(1e-5*v)-field(-1e-5*v))/2e-5-L@v);assert jacerr<1e-6,jacerr
    def response(omega):
        z=solve(1j*omega*np.eye(len(L))-L,drive); yy=U@z[:m]
        power=float(np.real(np.vdot(z[m:m+k]/Z,bp[nv:nv+k]))/2)
        loss=float(omega**2*np.sum(damping*abs(z[:m])**2)/2); assert power>0 and abs(power-loss)<1e-9
        # Mean field second-order equation: include state-dependent canonical inertia.
        def mean(step):
            zz=z/np.linalg.norm(z); u=zz.real*step; v=zz.imag*step
            force=(field(u)+field(-u)+field(v)+field(-v)-4*field(np.zeros(len(L))))*(np.linalg.norm(z)/step)**2/4
            return U@solve(L,-force)[:m]
        m1=mean(1e-3);m2=mean(5e-4)
        return dict(omega=omega,power=power,even=abs((rr-rr2)@yy/2)/np.sqrt(power),odd=abs((rr+rr2)@yy/2)/np.sqrt(power),
                    odd_state=float(np.linalg.norm(minus@yy)/np.linalg.norm(yy)),dc=float(rr@m2/power),dc_odd=float((rr+rr2)@m2/(2*power)),dc_step_difference=float(np.linalg.norm(m1-m2)/power))
    results=[response(float(o)) for o in (.5,1.,2.,3.,4.)]
    # Retain spectral extent and slowest poles; full spectrum reproducible from this checker.
    return dict(alpha=alpha,geo=geo,mat=mat,dx=dx,stationarity=grad,stiffness_min=margin,reflection_cross=cross,reflection_commutator=comm, jacobian_error=float(jacerr),max_pole_real=float(max(poles.real)),pole_count=len(poles),max_pole_frequency=float(max(abs(poles.imag))),slowest_poles=[[float(z.real),float(z.imag)] for z in sorted(poles,key=lambda z:(-z.real,z.imag))[:4]],response=results)


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',required=True);args=p.parse_args()
    donor=Path(__import__('check_engineered_gravity_w80_bilayer').__file__).read_bytes(); assert hashlib.sha1(b'blob '+str(len(donor)).encode()+b'\0'+donor).hexdigest()=='ac24532452e7418986d24a588d3b0c1ba00acd72'
    cases={'geo_composite':([-1.,.5],.2,0.),'geo_homogeneous':([-1.,-1.],.2,0.),'geo_normal':([.5,.5],.2,0.),'material_composite':([-1.,.5],0.,.02),'material_homogeneous':([-1.,-1.],0.,.02),'material_normal':([.5,.5],0.,.02),'material_reversed':([.5,-1.],0.,.02)}
    out={}
    for key,(a,g,m) in cases.items():
        out[key]=model(a,g,m); print(key,'cross',out[key]['reflection_cross'],'margin',out[key]['stiffness_min'],'at 2',out[key]['response'][2],flush=True)
    for a,b in zip(out['material_composite']['response'],out['material_reversed']['response']):
        assert abs(a['power']-b['power'])<1e-8 and abs(a['odd']-b['odd'])<1e-7 and abs(a['dc_odd']+b['dc_odd'])<1e-5
    for key in ('geo_homogeneous','geo_normal','material_homogeneous','material_normal'):
        assert max(r['odd'] for r in out[key]['response'])<1e-7
    out['material_refined']=model([-1.,.5],0.,.02,dx=.25)
    print('refined at .5',out['material_refined']['response'][0],flush=True)
    Path(args.receipt).write_text(json.dumps({'cases':out,'physical_calibration':False},separators=(',',':'))+'\n')
if __name__=='__main__':main()
