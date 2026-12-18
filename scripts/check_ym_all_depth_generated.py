#!/usr/bin/env python3
"""Actual native averaged Wilson finite-depth jets and curvature projector.
Reuse existing Chart, Inner and FFT operators. No uniform interacting/AF claim.
"""
import argparse
import json
import numpy as np
import torch as t
from check_ym_two_depth_generated import Chart, Inner, zeros, tapply, apply, fft

class GeneratedShell:
    def __init__(self,ch,previous):
        self.ch=ch; M=ch.M; N=M**4; m=2*M
        def blocks(X):
            z=X.toarray().reshape(m**4,4,-1)
            return apply(previous.K,z,m).reshape(ch.E,-1)
        u=blocks(ch.U[:,:45]);v=blocks(ch.V[:,:4])
        self.H=fft((ch.U.T@u).reshape(N,45,45),M)
        B=fft((ch.U.T@v).reshape(N,45,4),M)
        C=fft((ch.V.T@v).reshape(N,4,4),M)
        assert np.max(abs(self.H-self.H.conj().transpose(0,2,1)))<1e-9
        G=np.linalg.inv(self.H); T=-G@B
        self.G=t.from_numpy(G);self.T=t.from_numpy(T)
        self.K=C+B.conj().transpose(0,2,1)@T
        assert np.max(abs(self.K-self.K.conj().transpose(0,2,1)))<1e-9
        assert np.linalg.eigvalsh(self.K).min()>-1e-9
        assert np.max(abs(self.H@G-np.eye(45)))<1e-9
        print('generated side',M,'relative spectrum',float(np.linalg.eigvalsh(self.H).min()),float(np.linalg.eigvalsh(self.H).max()),flush=True)
    def lin(self,q):return tapply(self.T,q,self.ch.M)
    def inv(self,g):return tapply(self.G,g,self.ch.M)

class History:
    def __init__(self,depth,M):
        self.depth=depth;self.M=M
        sizes=[M*2**k for k in reversed(range(depth))]
        self.shells=[Inner(Chart(sizes[0]))]
        for m in sizes[1:]:self.shells.append(GeneratedShell(Chart(m),self.shells[-1]))
    def descend(self,q,residuals):
        # Independent triangular relative coordinates x_j; q is a 3-jet.
        for shell,x in zip(reversed(self.shells[1:]),reversed(residuals[1:])):
            v=tuple(shell.lin(a)+b for a,b in zip(q,x))
            q=shell.ch.jets(v,q)
        s=self.shells[0];v=tuple(s.lin(a)+b for a,b in zip(q,residuals[0]))
        return s.ch.action(v,q)
    def fields(self):
        return [t.zeros((s.ch.M**4,45,3),requires_grad=True) for s in self.shells]
    def check(self,q):
        xs=self.fields();raw=self.descend(zeros(q),[zeros(x) for x in xs]);g0=t.autograd.grad(raw[0],xs,retain_graph=True)
        assert max(float(g.abs().max()) for g in g0)<1e-9
        gs=t.autograd.grad(raw[1],xs);cor=[-s.inv(g) for s,g in zip(self.shells,gs)]
        debt=[float((g*c).sum()/2) for g,c in zip(gs,cor)]
        actual=self.descend(zeros(q),[(x.detach(),c,t.zeros_like(c)) for x,c in zip(xs,cor)])
        predicted=float(raw[2].detach())+sum(debt)
        assert abs(float(actual[2])-predicted)<1e-8*(1+abs(predicted))
        assert np.max(abs(actual[:2].detach().numpy()-raw[:2].detach().numpy()))<1e-8
        quad=float((q*tapply(t.from_numpy(self.shells[-1].K),q,self.M)).sum()/2)
        assert abs(float(actual[0])-quad)<1e-8*(1+abs(quad))
        return {'S':actual.detach().numpy().tolist(),'raw4':float(raw[2].detach()),'tree':debt,'linear_residual':max(float(g.abs().max()) for g in g0)}
    def mark(self):
        first=self.shells[0];A=first.ch.A;B=first.ch.B
        ids=[0,1,A.shape[0]//2,A.shape[0]-1];N=first.ch.M**4
        g=A[ids].T.toarray().reshape(N,45,-1);q=B[ids].T.toarray().reshape(N,4,-1)
        grams=[];sol=[]
        for i,s in enumerate(self.shells):
            x=apply(s.G.numpy(),g,s.ch.M);sol.append(x)
            grams.append(g.reshape(-1,len(ids)).T@x.reshape(-1,len(ids)))
            z=s.T.numpy().conj().transpose(0,2,1)@fft(g,s.ch.M)
            q=q+np.fft.ifftn(z.reshape((s.ch.M,)*4+(4,len(ids))),axes=(0,1,2,3)).reshape(q.shape).real
            if i+1<len(self.shells):
                ch=self.shells[i+1].ch;z=q.reshape(ch.E,-1)
                g=(ch.U.T@z).reshape(ch.M**4,45,-1);q=(ch.V.T@z).reshape(ch.M**4,4,-1)
        joint=sum(grams)
        assert all(np.linalg.eigvalsh(a).min()>-1e-9 for a in grams)
        assert np.linalg.eigvalsh(np.eye(len(ids))-joint).min()>-1e-9
        q=np.zeros((self.M**4,4,len(ids)))
        for i in reversed(range(len(self.shells))):
            s=self.shells[i]
            z=s.T.numpy()@fft(q,s.ch.M)
            v=sol[i]+np.fft.ifftn(z.reshape((s.ch.M,)*4+(45,len(ids))),axes=(0,1,2,3)).reshape(sol[i].shape).real
            if i: q=(s.ch.U@v.reshape(-1,len(ids))+s.ch.V@q.reshape(-1,len(ids))).reshape((2*s.ch.M)**4,4,-1)
            else: f=s.ch.A@v.reshape(-1,len(ids))+s.ch.B@q.reshape(-1,len(ids))
        assert np.max(abs(f[ids]-joint))<1e-9
        assert np.max(abs(f.T@f-joint))<1e-9
        return {'layer_traces':[float(np.trace(a)) for a in grams],'total_trace':float(np.trace(joint)),'projector_defect':float(np.max(abs(f.T@f-joint)))}

def run(depth,M):
    h=History(depth,M);N=M**4;q=t.zeros((N,4,3));q[:,1,2]=1;q[:,2,0]=1
    noncommuting=h.check(q);general=h.check(t.from_numpy(np.random.default_rng(369).integers(-3,4,size=(N,4,3))/4));marks=h.mark()
    out={'depth':depth,'side':M,'noncommuting':noncommuting,'general':general,'marks':marks}
    print(json.dumps(out),flush=True);return out
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--depth',type=int,default=3);p.add_argument('--side',type=int,default=1);a=p.parse_args();assert a.depth>0 and a.side>0
    run(a.depth,a.side)
