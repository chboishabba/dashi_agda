#!/usr/bin/env python3
"""Actual second generated shell determinant jet on final side one.
Finite constant Cartan holonomy, NOT low-momentum or AF coefficient.
"""
import numpy as np
import torch as t
from check_ym_two_depth_generated import Chart, Inner, zeros, tapply, apply, fft

def run():
    outer=Chart(1);inner=Inner(Chart(2));N1=16
    X=outer.U.toarray().reshape(N1,4,45)
    H=outer.U.T@apply(inner.K,X,2).reshape(outer.E,45);G=np.linalg.inv(H)
    q=t.zeros((1,4,3));q[:,1,2]=1
    y=t.zeros((1,45,3),requires_grad=True);x=t.zeros((16,45,3),requires_grad=True)
    u=outer.jets(zeros(y),zeros(q));w=inner.lin(u[0])+x
    s=inner.ch.action((w,inner.lin(u[1]),inner.lin(u[2])),u)
    # Rechart w = T u + x (unit relative triangular Jacobian). At Cartan
    # background cubic stationary residual vanishes. H0 is block diagonal.
    gy2,gx2=t.autograd.grad(s[0],(y,x),retain_graph=True)
    gy3,gx3=t.autograd.grad(s[1],(y,x),create_graph=True,retain_graph=True)
    gy4=t.autograd.grad(s[2],y,create_graph=True,retain_graph=True)[0]
    assert max(float(a.detach().abs().max()) for a in (gy2,gx2,gy3,gx3))<1e-10
    h1=np.zeros((45,45,3));h2=np.zeros((45,45,3));cross=np.zeros((45,16,45,3));hz=np.zeros((45,45))
    for k in range(45):
        a,b=t.autograd.grad(gy3[0,k,0],(y,x),retain_graph=True)
        c=t.autograd.grad(gy4[0,k,0],y,retain_graph=True)[0]
        d=t.autograd.grad(gy4[0,k,2],y,retain_graph=True)[0]
        h1[k]=a.detach().numpy()[0];h2[k]=c.detach().numpy()[0];cross[k]=b.detach().numpy();hz[k]=d.detach().numpy()[0,:,2]
        if k%10==0:print('generated columns',k+1,'/45',flush=True)
    B=h1[:,:,1];raw=h2[:,:,0];C=cross[:,:,:,1].reshape(45,-1)
    assert np.max(abs(B+B.T))<1e-9 and np.max(abs(raw-raw.T))<1e-9
    assert np.max(abs(h1[:,:,[0,2]]))<1e-9 and np.max(abs(cross[:,:,:,[0,2]]))<1e-9
    # Exact coefficient of Schur complement: H2_eff=H2_yy-H1_yx A0^-1 H1_xy.
    P=apply(inner.G.numpy(),C.T.reshape(16,45,45),2).reshape(720,45)
    debt=C@P;eff=raw-debt
    assert np.linalg.eigvalsh(debt).min()>-1e-9
    assert np.max(abs(eff-eff.T))<1e-9
    tad_raw=.5*np.trace(G@(2*raw+hz));tad=.5*np.trace(G@(2*eff+hz));bubble=-.5*np.trace(G@B@G@B.T)
    print('second shell constant Cartan: raw tadpole',tad_raw,'tree correction',tad-tad_raw,'tadpole',tad,'bubble',bubble,'det Gamma2',tad+bubble,flush=True)
    print('PASS generated second-shell determinant jet; not cumulative Haar or low-p coefficient',flush=True)
if __name__=='__main__':run()
