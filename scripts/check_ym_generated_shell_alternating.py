#!/usr/bin/env python3
"""Second generated shell at p=pi on final side two; finite float64 diagnostic.
Exploit translation characters of the external Cartan wave, not bare vertices.
"""
from itertools import product
import numpy as np
import torch as t
from check_ym_two_depth_generated import Chart, Inner, zeros, tapply, apply, fft

def run(M=2):
    outer=Chart(M);inner=Inner(Chart(2*M));N=M**4;N1=(2*M)**4
    def kernel(X):
        inp=X.toarray().reshape(N1,4,-1);y=apply(inner.K,inp,2*M).reshape(outer.E,-1)
        return fft((outer.U.T@y).reshape(N,45,-1),M)
    H=kernel(outer.U[:,:45]);B=kernel(outer.V[:,:4]);G=np.linalg.inv(H)
    sites=list(product(range(M),repeat=4));phase=np.array([(-1.)**b[0] for b in sites]);q=t.zeros((N,4,3));q[:,1,2]=t.from_numpy(phase)
    y=tapply(t.from_numpy(-G@B),q,M).detach().requires_grad_();x=t.zeros((N1,45,3),requires_grad=True)
    u=outer.jets(zeros(y),zeros(q));w=inner.lin(u[0])+x
    s=inner.ch.action((w,inner.lin(u[1]),inner.lin(u[2])),u)
    gy2,gx2=t.autograd.grad(s[0],(y,x),retain_graph=True);gy3,gx3=t.autograd.grad(s[1],(y,x),create_graph=True,retain_graph=True);gy4=t.autograd.grad(s[2],y,create_graph=True,retain_graph=True)[0]
    assert max(float(a.detach().abs().max()) for a in (gy2,gx2,gy3,gx3))<1e-9
    h1=np.zeros((45,N,45));h2=np.zeros_like(h1);hz=np.zeros_like(h1);cross=np.zeros((45,N1,45))
    for k in range(45):
        a,b=t.autograd.grad(gy3[0,k,0],(y,x),retain_graph=True);c=t.autograd.grad(gy4[0,k,0],y,retain_graph=True)[0];d=t.autograd.grad(gy4[0,k,2],y,retain_graph=True)[0]
        assert float(a[:,:,[0,2]].abs().max())<1e-9 and float(b[:,:,[0,2]].abs().max())<1e-9
        h1[k]=a.detach().numpy()[:,:,1];h2[k]=c.detach().numpy()[:,:,0];hz[k]=d.detach().numpy()[:,:,2];cross[k]=b.detach().numpy()[:,:,1]
        if k%5==0:print('columns',k+1,'/45',flush=True)
    P=apply(inner.G.numpy(),cross.transpose(1,2,0),2*M).reshape(N1*45,45)
    debt=[]
    for b,sb in zip(sites,phase):
        shifted=np.roll(cross.reshape((45,)+(2*M,)*4+(45,)),tuple(2*i for i in b),axis=(1,2,3,4)).reshape(45,-1)
        debt.append(sb*(P.T@shifted.T))
    debt=np.stack(debt,axis=1);eff=h2-debt
    def dense(rows,character):
        return np.concatenate([character[i]*np.roll(rows.reshape((45,)+(M,)*4+(45,)),b,axis=(1,2,3,4)).reshape(45,-1) for i,b in enumerate(sites)],axis=0)
    BB=dense(h1,phase);R=dense(h2,np.ones(N));E=dense(eff,np.ones(N));Z=dense(hz,np.ones(N));D=R-E
    gcol=apply(G,np.eye(N*45)[:,:45].reshape(N,45,45),M);GG=dense(gcol.transpose(2,0,1),np.ones(N))
    assert np.max(abs(BB+BB.T))<1e-8 and np.max(abs(E-E.T))<1e-8 and np.max(abs(D-D.T))<1e-8
    assert np.linalg.eigvalsh(D).min()>-1e-8
    raw=.5*np.trace(GG@(2*R+Z));tad=.5*np.trace(GG@(2*E+Z));bubble=-.5*np.trace(GG@BB@GG@BB.T)
    vv=y.detach().numpy()[:,:,2].ravel();xx=np.zeros(outer.E+1);xx[outer.free]=vv;l=xx[outer.l1]+xx[outer.l2];r=xx[outer.r];haar=np.dot(vv,vv)/3+4*np.sum((l*r).mean(1)-l.mean(1)*r.mean(1))
    print('actual generated second shell M',M,'p=pi raw tadpole',raw,'tree correction',tad-raw,'tadpole',tad,'bubble',bubble,'haar',haar,'Gamma2',tad+bubble+haar,flush=True)
    print('PASS second-shell finite alternating coefficient; previous Gamma transport and low-p limit not included',flush=True)
if __name__=='__main__':run()
