#!/usr/bin/env python3
"""Finite physical similarity-PDE Galerkin search, not a blow-up certificate.
Basis: curl of polynomial Gaussian vector potentials on R^3. Tests use
homogeneous H1 inner product; gradients of pressure vanish by parts.
Gauss-Hermite quadrature integrates the polynomial Gaussian products;
floating assembly and solve are diagnostic only. No external profile data.
"""
import argparse
import json
import numpy as np
import sympy as sp
from scipy.optimize import least_squares
from numpy.polynomial.hermite import hermgauss

x = sp.symbols('x y z', real=True)

def d(p, j):
    return sp.expand(sp.diff(p, x[j]) - x[j]*p)

def lap(v):
    return [sp.expand(sum(d(d(p,j),j) for j in range(3))) for p in v]

def basis():
    out=[]
    for p in (sp.Integer(1), *x):
        for k in range(3):
            a=[sp.Integer(0)]*3; a[k]=p
            v=[d(a[(j+2)%3],(j+1)%3)-d(a[(j+1)%3],(j+2)%3) for j in range(3)]
            assert sp.expand(sum(d(v[j],j) for j in range(3))) == 0
            out.append(v)
    return out

def quadrature(weight, n):
    a,w=hermgauss(n)
    xyz=np.meshgrid(*([a/np.sqrt(weight)]*3),indexing='ij')
    ws=np.prod(np.meshgrid(w,w,w,indexing='ij'),axis=0).ravel()/weight**1.5
    return [z.ravel() for z in xyz],ws

def values(fields, xyz):
    return np.array([[np.broadcast_to(np.asarray(sp.lambdify(x,p,'numpy')(*xyz),dtype=float),xyz[0].shape) for p in v] for v in fields])

def assemble(n, nu):
    b=basis(); lb=lap(b[0]) # verify polynomial derivative convention
    del lb
    neg_lap=[[-p for p in lap(v)] for v in b]
    linear=[[sp.expand((p+sum(x[j]*d(p,j) for j in range(3)))/2 + nu*q) for p,q in zip(v,l)] for v,l in zip(b,neg_lap)]
    xyz,w=quadrature(1.,n); test=values(neg_lap,xyz)
    M=np.einsum('icq,jcq,q->ij',test,values(b,xyz),w)
    L=np.einsum('icq,jcq,q->ij',test,values(linear,xyz),w)
    xyz,w=quadrature(1.5,n); test=values(neg_lap,xyz); u=values(b,xyz)
    du=np.stack([values([[d(p,j) for p in v] for v in b],xyz) for j in range(3)],axis=1)
    C=np.einsum('icq,jaq,kacq,q->ijk',test,u,du,w,optimize=True)
    eig,U=np.linalg.eigh((M+M.T)/2); keep=eig>1e-9*eig.max()
    Q=U[:,keep]/np.sqrt(eig[keep]); A=Q.T@L@Q
    B=np.einsum('ia,jb,kc,ijk->abc',Q,Q,Q,C,optimize=True)
    return Q,A,B,float(np.linalg.norm(Q.T@M@Q-np.eye(Q.shape[1]))),M,L,C

def temporal(K, period):
    t=2*np.pi*np.arange(4*K+1)/(4*K+1)
    E=[np.ones_like(t)]; D=[np.zeros_like(t)]
    for k in range(1,K+1):
        E += [np.sqrt(2)*np.cos(k*t),np.sqrt(2)*np.sin(k*t)]
        D += [-np.sqrt(2)*k*2*np.pi/period*np.sin(k*t),np.sqrt(2)*k*2*np.pi/period*np.cos(k*t)]
    return np.array(E).T,np.array(D).T

def solve(A,B,K,period,starts,seed,max_nfev):
    E,D=temporal(K,period); d=A.shape[0]; shape=(2*K+1,d); rng=np.random.default_rng(seed)
    def residual(v, amp):
        u=E@v; lin=D@v+u@A.T
        conv=np.einsum('ijk,tj,tk->ti',B,u,u,optimize=True)
        return E.T@(lin+amp*conv)/len(E)
    def fun(z):
        raw=z[:-1].reshape(shape); norm=np.linalg.norm(raw); v=raw/max(norm,1e-30); a=np.exp(z[-1]); return np.r_[residual(v,a).ravel(), norm**2-1]
    best=None
    for _ in range(starts):
        v=rng.normal(size=shape); v/=np.linalg.norm(v)
        z=np.r_[v.ravel(),np.log(10.)]
        low=np.r_[np.full(v.size,-np.inf),-5.]; high=np.r_[np.full(v.size,np.inf),8.]
        fit=least_squares(fun,z,bounds=(low,high),max_nfev=max_nfev,ftol=1e-9,xtol=1e-9,gtol=1e-9)
        v=fit.x[:-1].reshape(shape); a=float(np.exp(fit.x[-1])); norm=float(np.linalg.norm(v)); v=v/max(norm,1e-30); osc=float(np.linalg.norm(v[1:])); err=float(np.linalg.norm(residual(v,a)))
        row={'normalized_residual':err,'norm_error':abs(norm**2-1),'amplitude':a,'oscillatory_fraction':osc,'nfev':fit.nfev,'coefficients':(a*v).tolist()}
        row['finite_nonzero_recurrent_candidate']=err<1e-7 and row['norm_error']<1e-7 and osc>1e-3
        score=(err**2+row['norm_error']**2)**.5
        if best is None or score<best[0]: best=(score,row)
    return best[1]

def main():
    p=argparse.ArgumentParser(); p.add_argument('--period',type=float,default=1.); p.add_argument('--nu',type=float,default=1.); p.add_argument('--harmonics',type=int,default=1); p.add_argument('--starts',type=int,default=2); p.add_argument('--seed',type=int,default=369); p.add_argument('--max-nfev',type=int,default=30); p.add_argument('--output'); a=p.parse_args()
    if a.nu<=0 or a.period<=0 or min(a.harmonics,a.starts,a.max_nfev)<1: p.error('positive inputs required')
    Q,A,B,orth,M,L,C=assemble(6,a.nu); _,_,_,_,M2,L2,C2=assemble(8,a.nu)
    quad=max(float(np.max(np.abs(v-w))) for v,w in ((M,M2),(L,L2),(C,C2)))
    lower=float(np.linalg.eigvalsh((A+A.T)/2).min())
    assert orth<1e-10 and quad<1e-9 and lower>=.25-1e-10
    result={'basis_rank':len(A),'h1_orthogonality_error':orth,'quadrature_crosscheck_max':quad,'linear_h1_coercivity_min':lower,'period':a.period,'nu':a.nu,'harmonics':a.harmonics,'starts':a.starts,'seed':a.seed,'max_nfev':a.max_nfev,'basis_change':Q.tolist(),'best':solve(A,B,a.harmonics,a.period,a.starts,a.seed,a.max_nfev),'pde_certificate':False,'clay_promotion':False}
    s=json.dumps(result,indent=2,allow_nan=False); print(s)
    if a.output:
        from pathlib import Path
        Path(a.output).write_text(s+'\n')
if __name__=='__main__': main()
