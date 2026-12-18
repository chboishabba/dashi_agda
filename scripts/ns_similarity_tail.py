#!/usr/bin/env python3
"""Unforced NS similarity Galerkin on R^3, algebraic tails; diagnostic only.
A=P(x)(1+|x|^2)^(-a)e_k, W=curl A, P homogeneous harmonic.
Tail a=d/2 (d>0), core a=d/2+1. Only static leading tails.
"""
import argparse,json,time
import numpy as np
from scipy.optimize import least_squares
from numpy.polynomial.legendre import leggauss


def grid(n):
    z,w=leggauss(n); t=(z+1)/2; r=t/(1-t)
    mu,wm=leggauss(8); phi=np.arange(16)*2*np.pi/16
    R,U,F=np.meshgrid(r,mu,phi,indexing='ij')
    x=np.stack((R*np.sqrt(1-U*U)*np.cos(F),R*np.sqrt(1-U*U)*np.sin(F),R*U),axis=-1).reshape(-1,3)
    weights=(w[:,None,None]/2*r[:,None,None]**2/(1-t[:,None,None])**2*wm[None,:,None]*np.ones((1,1,16))*2*np.pi/16).ravel()
    return x,weights


def fields(x, degree):
    n=len(x); r2=np.sum(x*x,axis=1); q=1+r2; I=np.eye(3)
    polys=[(0,np.ones(n),np.zeros_like(x),np.zeros((n,3,3)))]
    for j in range(3): polys.append((1,x[:,j],np.broadcast_to(I[j],x.shape),np.zeros((n,3,3))))
    if degree==2:
        for j,k in [(0,1),(0,2),(1,2)]:
            H=np.outer(I[j],I[k])+np.outer(I[k],I[j]); polys.append((2,x[:,j]*x[:,k],x@H,np.broadcast_to(H,(n,3,3))))
        for j,k in [(0,1),(1,2)]:
            H=2*(np.outer(I[j],I[j])-np.outer(I[k],I[k])); polys.append((2,x[:,j]**2-x[:,k]**2,x@H,np.broadcast_to(H,(n,3,3))))
    vs=[]; gs=[]; ls=[]; ds=[]; core=0
    for tail in (False,True):
        for d,P,G,H in polys:
            if tail and d==0: continue
            a=d/2+(0 if tail else 1)
            f=q**(-a); fp=-a*f/q; fpp=-(a+1)*fp/q; fppp=-(a+2)*fpp/q
            grad=f[:,None]*G+2*(P*fp)[:,None]*x
            hess=f[:,None,None]*H+2*fp[:,None,None]*(G[:,:,None]*x[:,None,:]+x[:,:,None]*G[:,None,:]+P[:,None,None]*I)+4*(P*fpp)[:,None,None]*x[:,:,None]*x[:,None,:]
            lapgrad=((4*d+6)*fp+4*r2*fpp)[:,None]*G+(P*((8*d+20)*fpp+8*r2*fppp))[:,None]*x
            # W+x.grad W = curl((x.grad P f)e_k); evaluate cancellation analytically.
            b=(d-2*a)*f+2*a*f/q; bp=(d-2*a)*fp+2*a*(fp/q-f/q**2)
            driftgrad=b[:,None]*G+2*(P*bp)[:,None]*x
            for k in range(3):
                vs.append(np.cross(grad,I[k])); gs.append(np.cross(hess.transpose(0,2,1),I[k])); ls.append(-np.cross(lapgrad,I[k])); ds.append(np.cross(driftgrad,I[k])/2)
                if not tail: core+=1
    return np.array(vs),np.array(gs),np.array(ls),np.array(ds),core


def assemble(n,degree,nu):
    x,w=grid(n); U,G,L,D,nc=fields(x,degree)
    M=np.einsum('inac,jnac,n->ij',G,G,w,optimize=True)
    Lmat=np.einsum('inc,jnc,n->ij',L,D+nu*L,w,optimize=True)
    d=len(U); C=np.empty((d,d,d)); weighted=(L*w[None,:,None]).reshape(d,-1)
    for j in range(d):
        adv=np.einsum('na,knac->knc',U[j],G,optimize=True)
        C[:,j,:]=weighted@adv.reshape(d,-1).T
    return M,Lmat,C,nc


def whiten(M,nc):
    def pos(A):
        v,Q=np.linalg.eigh((A+A.T)/2); keep=v>1e-10*v.max(); return Q[:,keep]/np.sqrt(v[keep])
    d=len(M); core=pos(M[:nc,:nc]); Qc=np.vstack((core,np.zeros((d-nc,core.shape[1]))))
    E=np.eye(d)[:,nc:]; E-=Qc@(Qc.T@M@E); Qt=E@pos(E.T@M@E)
    return np.column_stack((Qc,Qt)),Qc.shape[1]


def transform(M,L,C,nc):
    Q,c=whiten(M,nc); A=Q.T@L@Q; B=np.einsum('ia,jb,kc,ijk->abc',Q,Q,Q,C,optimize=True); B=(B+B.transpose(0,2,1))/2
    return Q,c,A,B


def temporal(K):
    t=2*np.pi*np.arange(4*K+1)/(4*K+1); E=[np.ones_like(t)]; D=[np.zeros_like(t)]
    for k in range(1,K+1):
        E.extend([np.sqrt(2)*np.cos(k*t),np.sqrt(2)*np.sin(k*t)]); D.extend([-np.sqrt(2)*k*np.sin(k*t),np.sqrt(2)*k*np.cos(k*t)])
    return np.array(E).T,np.array(D).T


def search(A,B,c,K,period,starts,seed,max_nfev,minosc):
    d=len(A); E,D=temporal(K); nt=len(E); mask=np.ones((2*K+1,d),bool); mask[1:,c:]=False
    ind=np.argwhere(mask); m=len(ind); Jv=np.zeros((2*K+1,d,m)); Jv[ind[:,0],ind[:,1],np.arange(m)]=1
    Ju=np.einsum('th,hdi->tdi',E,Jv); Jdu=np.einsum('th,hdi->tdi',D,Jv)
    osc=ind[:,0]>0; rng=np.random.default_rng(seed); best=None
    # Hard feasible chart: exact unit shape and oscillatory norm >= minosc.
    # The oscillatory direction is undefined at raw_osc=0; do not admit it.
    def chart(raw):
        norm=np.linalg.norm(raw); o=np.linalg.norm(raw[osc]); b=np.sqrt(1-minosc**2)
        if min(norm,o)<1e-30: raise ValueError('degenerate shape chart')
        unit=raw/norm; u=np.where(osc,raw/o,0.); z=o/norm; f=np.sqrt(minosc**2+b*b*z*z)
        v=np.where(osc,f*u,b*unit)
        du=(np.diag(osc.astype(float))-np.outer(u,u))/o
        dz=(u-z*unit)/norm
        dv=np.diag((~osc).astype(float))@(b*(np.eye(m)-np.outer(unit,unit))/norm)+f*du+np.outer(u,b*b*z*dz/f)
        return v,dv,norm,unit
    E2,_=temporal(2*K); t2=2*np.pi*np.arange(len(E2))/len(E2)
    # Independent temporal quadrature, test all harmonics to 2K.
    Echeck=np.column_stack([np.ones(len(t2))]+[f(k*t2)*np.sqrt(2) for k in range(1,K+1) for f in (np.cos,np.sin)])
    for k in range(starts):
        v=rng.normal(size=m); v/=np.linalg.norm(v)
        template=np.einsum('hdi,i->hd',Jv,v); phase=(E.T@(D@template)/nt)[mask]; phase/=np.linalg.norm(phase)
        def evaluate(z,jac=False):
            v,dv,norm,unit=chart(z[:m]); a=np.exp(z[m]); omega=2*np.pi/np.exp(z[m+1]); V=np.einsum('hdi,i->hd',Jv,v); u=E@V; du=D@V
            n=np.einsum('ijk,tj,tk->ti',B,u,u,optimize=True); res=E.T@(omega*du+u@A.T+a*n)/nt
            # Test every retained harmonic, including oscillatory tail directions.
            if not jac: return np.r_[res.ravel(),norm-1,phase@v]
            Jn=2*np.einsum('ijk,tj,tkl->til',B,u,Ju,optimize=True)
            dr=np.einsum('th,tdi->hdi',E,omega*Jdu+np.einsum('ab,tbi->tai',A,Ju)+a*Jn)/nt
            J=np.zeros((res.size+2,m+2)); J[:res.size,:m]=dr.reshape(res.size,m); J[:res.size,m]=(E.T@(a*n)/nt).ravel(); J[:res.size,m+1]=(E.T@(-omega*du)/nt).ravel(); J[-1,:m]=phase
            J[:,:m]=J[:,:m]@dv; J[-2,:m]=unit
            return J
        z=np.r_[v,np.log(10.),np.log(period)]; lo=np.r_[np.full(m,-np.inf),-5.,np.log(period/4)]; hi=np.r_[np.full(m,np.inf),8.,np.log(period*4)]
        if k==0:
            h=1e-6; rng_check=np.random.default_rng(42); direction=rng_check.normal(size=len(z)); direction/=np.linalg.norm(direction)
            jacerr=np.linalg.norm((evaluate(z+h*direction)-evaluate(z-h*direction))/(2*h)-evaluate(z,True)@direction); assert jacerr<1e-5, jacerr
        fit=least_squares(evaluate,z,jac=lambda z:evaluate(z,True),bounds=(lo,hi),max_nfev=max_nfev,ftol=1e-9,xtol=1e-9,gtol=1e-9)
        z=fit.x; v,_,vn,_=chart(z[:m]); rr=evaluate(z); r=float(np.linalg.norm(rr[:-2])); oscfrac=float(np.linalg.norm(v[osc])); V=np.einsum('hdi,i->hd',Jv,v); amp=float(np.exp(z[m])); uc=Echeck@V; nonlinear=amp*np.einsum('ijk,tj,tk->ti',B,uc,uc,optimize=True); tail=E2[:,2*K+1:].T@nonlinear/len(E2); row=dict(normalized_residual=r,discarded_temporal_residual=float(np.linalg.norm(tail)),shape_norm_error=float(abs(np.linalg.norm(v)-1)),raw_gauge_error=float(abs(vn-1)),phase_error=float(abs(rr[-1])),oscillatory_fraction=oscfrac,amplitude=amp,period=float(np.exp(z[m+1])),nfev=fit.nfev,coefficients=(amp*V).tolist())
        row['finite_candidate']=r<1e-7 and row['discarded_temporal_residual']<1e-7 and row['shape_norm_error']<1e-7 and row['phase_error']<1e-7 and oscfrac>=minosc-1e-7
        score=r+10*row['shape_norm_error']+max(0.,minosc-oscfrac)
        if best is None or score<best[0]: best=(score,row)
        print(f'start {k+1}/{starts}: residual={r:.6g} osc={oscfrac:.6g} norm={vn:.6g}',flush=True)
    return best[1],float(jacerr)


def main():
    p=argparse.ArgumentParser(); p.add_argument('--degree',type=int,choices=[1,2],default=1); p.add_argument('--radial',type=int,default=24); p.add_argument('--harmonics',type=int,default=1); p.add_argument('--nu',type=float,default=1.); p.add_argument('--period',type=float,default=1.); p.add_argument('--starts',type=int,default=2); p.add_argument('--seed',type=int,default=369); p.add_argument('--max-nfev',type=int,default=40); p.add_argument('--min-osc',type=float,default=.1); p.add_argument('--output'); a=p.parse_args()
    if min(a.radial,a.harmonics,a.starts,a.max_nfev)<1 or a.nu<=0 or a.period<=0 or not 0<a.min_osc<1: p.error('invalid inputs')
    t=time.monotonic(); M,L,C,nc=assemble(a.radial,a.degree,a.nu); M2,L2,C2,_=assemble(a.radial+12,a.degree,a.nu); Q,c,A,B=transform(M2,L2,C2,nc)
    err=max(float(np.max(np.abs(v-w))) for v,w in ((M,M2),(L,L2),(C,C2))); orth=float(np.linalg.norm(Q.T@M2@Q-np.eye(len(A)))); lower=float(np.linalg.eigvalsh((A+A.T)/2).min()); assert orth<1e-8 and lower>=.25-1e-8
    print(f'assembled {len(A)} modes ({c} core) in {time.monotonic()-t:.2f}s; quadrature delta {err:.3g}',flush=True)
    best,jac=search(A,B,c,a.harmonics,a.period,a.starts,a.seed,a.max_nfev,a.min_osc)
    result=dict(config=vars(a),rank=len(A),core_rank=c,tail_rank=len(A)-c,quadrature_crosscheck_max=err,orthogonality_error=orth,linear_h1_coercivity_min=lower,jacobian_directional_error=jac,basis_change=Q.tolist(),best=best,pde_certificate=False,clay_promotion=False,elapsed_seconds=time.monotonic()-t)
    s=json.dumps(result,indent=2,allow_nan=False); print(s if not a.output else json.dumps({k:v for k,v in result.items() if k not in ('basis_change','best')}));
    if a.output:
        from pathlib import Path
        Path(a.output).write_text(s+'\n')
if __name__=='__main__': main()
