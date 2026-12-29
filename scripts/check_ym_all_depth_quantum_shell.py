#!/usr/bin/env python3
"""Outer generated shell of an arbitrary finite-depth native Wilson history.
Cartan external real translation character (constant, or pi along axis 0).
Float64 finite determinant/Haar Taylor coefficient, not cumulative AF.
"""
import argparse
from itertools import product
import numpy as np
import torch as t
from check_ym_all_depth_generated import History
from check_ym_two_depth_generated import zeros, apply

def run(depth,M,alternating):
    assert depth>=1 and M>=1 and (not alternating or M%2==0)
    h=History(depth,M); outer=h.shells[-1];N=M**4
    sites=list(product(range(M),repeat=4));phase=np.array([(-1.)**b[0] if alternating else 1. for b in sites]);q=t.zeros((N,4,3));q[:,1,2]=t.from_numpy(phase)
    xs=h.fields(); y=xs[-1];s=h.descend(zeros(q),[zeros(x) for x in xs])
    g2=t.autograd.grad(s[0],xs,retain_graph=True);g3=t.autograd.grad(s[1],xs,create_graph=True,retain_graph=True);g4=t.autograd.grad(s[2],y,create_graph=True,retain_graph=True)[0]
    assert max(float(a.detach().abs().max()) for a in (*g2,*g3))<1e-8
    B=np.zeros((45,N,45));R=np.zeros_like(B);Z=np.zeros_like(B)
    cross=[np.zeros((45,sh.ch.M**4,45)) for sh in h.shells[:-1]]
    for k in range(45):
        v=t.autograd.grad(g3[-1][0,k,0],xs,retain_graph=True)
        c=t.autograd.grad(g4[0,k,0],y,retain_graph=True)[0]
        d=t.autograd.grad(g4[0,k,2],y,retain_graph=True)[0]
        assert max(float(a[:,:,[0,2]].abs().max()) for a in v)<1e-8
        B[k]=v[-1].detach().numpy()[:,:,1];R[k]=c.detach().numpy()[:,:,0];Z[k]=d.detach().numpy()[:,:,2]
        for a,b in zip(cross,v[:-1]):a[k]=b.detach().numpy()[:,:,1]
        if k%5==0:print('outer root columns',k+1,'/45',flush=True)
    def dense(rows,character):
        return np.concatenate([character[i]*np.roll(rows.reshape((45,)+(M,)*4+(45,)),b,axis=(1,2,3,4)).reshape(45,-1) for i,b in enumerate(sites)],axis=0)
    BB=dense(B,phase);RR=dense(R,np.ones(N));ZZ=dense(Z,np.ones(N))
    G=outer.G.numpy();gcol=apply(G,np.eye(N*45)[:,:45].reshape(N,45,45),M);GG=dense(gcol.transpose(2,0,1),np.ones(N))
    assert np.max(abs(BB+BB.T))<1e-8 and np.max(abs(RR-RR.T))<1e-8 and np.max(abs(ZZ-ZZ.T))<1e-8
    debts=[]
    for sh,C in zip(h.shells[:-1],cross):
        m=sh.ch.M;ratio=m//M;assert ratio*M==m
        P=apply(sh.G.numpy(),C.transpose(1,2,0),m).reshape(m**4*45,45)
        cols=[]
        for b,sb in zip(sites,phase):
            shifted=np.roll(C.reshape((45,)+(m,)*4+(45,)),tuple(ratio*i for i in b),axis=(1,2,3,4)).reshape(45,-1)
            cols.append(sb*(P.T@shifted.T))
        D=dense(np.stack(cols,axis=1),np.ones(N))
        assert np.max(abs(D-D.T))<1e-8 and np.linalg.eigvalsh(D).min()>-1e-8
        debt=-float(np.trace(GG@D));assert debt<=1e-8;debts.append(debt)
    raw=.5*np.trace(GG@(2*RR+ZZ));bubble=-.5*np.trace(GG@BB@GG@BB.T)
    vv=outer.lin(q).detach().numpy()[:,:,2].ravel();ch=outer.ch;xx=np.zeros(ch.E+1);xx[ch.free]=vv;l=xx[ch.l1]+xx[ch.l2];r=xx[ch.r];haar=np.dot(vv,vv)/3+4*np.sum((l*r).mean(1)-l.mean(1)*r.mean(1))
    total=float(raw+sum(debts)+bubble+haar)
    print('depth',depth,'M',M,'alternating',alternating,'raw tadpole',raw,'mixed shell debts',debts,'same-shell bubble',bubble,'outer Haar',haar,'outer Gamma2',total,flush=True)
    if depth==2 and M==2 and alternating:assert abs(total+52.06769537035787)<1e-7
    if depth==2 and M==1 and not alternating:assert abs(total+3.3770833333333385)<1e-8
    print('PASS finite actual outer generated shell; prior transport and low-p limit not included',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--depth',type=int,default=3);p.add_argument('--side',type=int,default=1);p.add_argument('--alternating',action='store_true');a=p.parse_args();run(a.depth,a.side,a.alternating)
