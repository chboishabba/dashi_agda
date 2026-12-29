#!/usr/bin/env python3
"""Numerical actual Laurent integrand quadrature; diagnostic, NOT certified CT."""
import argparse,json,hashlib
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
from check_ym_corrected_loop_budget import assemble

def run(checkpoint,output,grids):
    raw=Path(checkpoint).read_bytes();data=json.loads(raw)
    H={tuple(k):m for k,m in data['H']};B=assemble(data,'bubble');T=assemble(data,'transverse');L=assemble(data,'longitudinal');zero=np.zeros((45,45))
    h={k[1:]:np.array([[float(Q(x)) for x in row] for row in m]) for k,m in H.items()};b={k:np.array(m,dtype=float) for k,m in B.items()};c={k:2*np.array(T.get(k,zero),dtype=float)+np.array(L.get(k,zero),dtype=float) for k in T.keys()|L.keys() if k[0]==2}
    def coeff(a):
        return np.array(list(a)),np.stack(list(a.values())).reshape(len(a),-1)
    hd,hm=coeff(h);bd,bm=zip(*(coeff({k[1:]:v for k,v in b.items() if k[0]==j}) for j in range(3)));cd,cm=coeff({k[1:]:v for k,v in c.items()})
    def val(k,d,m):return (np.exp(1j*(k@d.T))@m).reshape(-1,45,45)
    def tr(a,b):return np.einsum('nij,nji->n',a,b,optimize=True)
    results=[]
    for n in grids:
        sums=np.zeros(3);imag=0.;maxres=0.
        for lo in range(0,n**4,64):
            idx=np.arange(lo,min(n**4,lo+64));k=np.array(np.unravel_index(idx,(n,)*4)).T*2*np.pi/n
            hh=val(k,hd,hm);g=np.linalg.inv(hh);hs=val(k,hd,(-1j*hd[:,0,None])*hm);h2=val(k,hd,(-hd[:,0,None]**2/2)*hm);g1=-g@hs@g;g2=g@hs@g@hs@g-g@h2@g
            b0=val(k,bd[0],bm[0]);b1=1j*val(k,bd[1],bm[1]);b2=-val(k,bd[2],bm[2]);c2=-val(k,cd,cm)
            adj=lambda x:x.conj().swapaxes(-1,-2)
            td=tr(g,c2)/2
            bb=-(tr(g@b2@g,adj(b0))+tr(g@b0@g,adj(b2))+tr(g@b1@g,adj(b1))+tr(g@b1@g1,adj(b0))+tr(g@b0@g1,adj(b1))+tr(g@b0@g2,adj(b0)))/2
            imag=max(imag,float(np.max(np.abs(td.imag))),float(np.max(np.abs(bb.imag))))
            maxres=max(maxres,float(np.max(np.abs(hh@g-np.eye(45)))))
            sums+=np.array([td.real.sum(),bb.real.sum(),len(idx)*33/64])
        sums/=n**4;total=float(sums.sum());r={'M':n,'tadpole':sums[0],'bubble':sums[1],'haar':sums[2],'total':total,'bracket_adjoint':(total+25/128)/8,'imaginary_max':imag,'inverse_residual_max':maxres};results.append(r);print(r,flush=True)
        Path(output).write_text(json.dumps({'checkpoint_sha256':hashlib.sha256(raw).hexdigest(),'results':results,'scope':'float64 grid diagnostic only; no rounding or Fourier alias certification'},indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('checkpoint');p.add_argument('output');p.add_argument('--grids',nargs='+',type=int,default=[2,6,8,10,12]);a=p.parse_args();run(a.checkpoint,a.output,a.grids)
