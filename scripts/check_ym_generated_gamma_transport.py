#!/usr/bin/env python3
"""Transport actual prior Wilson one-loop quadratic at finite p=pi.
Local original-root Hessians and full finite Fourier aliases; no AF claim.
"""
from itertools import product
import numpy as np
import torch as t
from check_ym_two_depth_generated import Chart, Inner, zeros, tapply, apply, fft, bch

class Local:
    def __init__(self,ch):
        faces=ch.faces[ch.faceorder[:96]];links=np.unique(faces);qs=np.unique(ch.cross[links]);qs=qs[qs<ch.C]
        ls=[a[qs] for a in (ch.l1,ch.l2,ch.r)]
        touched=np.unique(np.concatenate((links,*[a.ravel() for a in ls])))
        fi={int(e):i for i,e in enumerate(ch.free)};vs=sorted(fi[int(e)] for e in touched if int(e) in fi);self.vs=np.array(vs);self.qs=qs;n=len(vs);self.n=n
        vi={v:i for i,v in enumerate(vs)};qi={v:i for i,v in enumerate(qs)};li={v:i for i,v in enumerate(links)}
        ix=lambda e:vi.get(fi.get(int(e),-1),n)
        self.l1,self.l2,self.r=(np.vectorize(ix)(a) for a in ls);self.cross=np.array([qi.get(ch.cross[e],len(qs)) for e in links]);self.rel=np.array([ix(e) for e in links]);self.faces=np.vectorize(li.get)(faces)
        self.A=ch.A[ch.faceorder[:96],:][:,vs].toarray();self.B=ch.B[ch.faceorder[:96],:][:,qs].toarray()
        self.vb=np.array(np.unravel_index(self.vs//45,(ch.M,)*4)).T;self.vt=self.vs%45;self.qb=np.array(np.unravel_index(qs//4,(ch.M,)*4)).T;self.qt=qs%4
    def action(self,v,q):
        x=t.cat((v,t.zeros((1,3))),0);z=t.zeros_like(x)
        lx=bch((x[self.l1],z[self.l1],z[self.l1]),(x[self.l2],z[self.l2],z[self.l2]));rx=(x[self.r],z[self.r],z[self.r]);qq=(-q[:,None,:],t.zeros_like(q[:,None,:]),t.zeros_like(q[:,None,:]))
        w1=q-(lx[0]+rx[0]).mean(1);z0=t.zeros_like(w1)
        def res(w):return bch(bch(bch(lx,tuple(a[:,None,:] for a in w)),rx),qq)
        w2=-res((w1,z0,z0))[1].mean(1);w3=-res((w1,w2,z0))[2].mean(1)
        wp=tuple(t.cat((a,t.zeros((1,3))),0)[self.cross] for a in (w1,w2,w3));u=bch((x[self.rel],z[self.rel],z[self.rel]),wp)
        f=[tuple(s*a[self.faces[:,k]] for a in u) for k,s in enumerate((1,1,-1,-1))];a,b,c=bch(bch(bch(*f[:2]),f[2]),f[3]);nn=(a*a).sum(-1)
        return (a*b).sum(),(a*c).sum()+(b*b).sum()/2-(nn*nn).sum()/24
    def hess(self,v,q):
        if not np.any(v) and not np.any(q):return np.zeros((self.n,self.n)),np.zeros((self.n,self.n))
        vv=t.zeros((self.n,3));vv[:,2]=t.from_numpy(v);vv.requires_grad_();qq=t.zeros((len(q),3));qq[:,2]=t.from_numpy(q)
        s3,s4=self.action(vv,qq);g3=t.autograd.grad(s3,vv,create_graph=True,retain_graph=True)[0][:,0];g4=t.autograd.grad(s4,vv,create_graph=True,retain_graph=True)[0][:,0]
        X=[];Y=[]
        for k in range(0,self.n,16):
            ds=t.eye(self.n)[k:k+16];X.append(t.autograd.grad(g3,vv,ds,is_grads_batched=True,retain_graph=True)[0][:,:,1].detach().numpy());Y.append(t.autograd.grad(g4,vv,ds,is_grads_batched=True,retain_graph=True)[0][:,:,0].detach().numpy())
        X=np.concatenate(X);Y=np.concatenate(Y);f=self.A@v+self.B@q;Z=-.5*self.A.T@(f[:,None]**2*self.A)
        assert np.max(abs(X+X.T))<1e-9 and np.max(abs(Y-Y.T))<1e-9
        return X,2*Y+Z
    def symbol(self,X,kin,kout):
        left=np.exp(-1j*self.vb@kout);right=np.exp(1j*self.vb@kin);out=np.zeros((45,45),complex)
        np.add.at(out,(self.vt[:,None],self.vt[None,:]),left[:,None]*X*right[None,:]);return out

def gamma(inner,q):
    ch=inner.ch;M=ch.M;N=M**4;loc=Local(ch);v=inner.lin(q).detach().numpy()[:,:,2];u=q.detach().numpy()[:,:,2];vh=fft(v,M)/N;qh=fft(u,M)/N;sites=list(product(range(M),repeat=4));lookup={k:i for i,k in enumerate(sites)};G=inner.G.numpy();td=bb=0.;seen=set()
    for i,k in enumerate(sites):
        if i in seen or np.linalg.norm(qh[i])<1e-10:continue
        opposite=tuple((-a)%M for a in k);j=lookup[opposite];seen.update((i,j));factor=1 if i==j else 2;e=2*np.pi*np.array(k)/M
        w=np.exp(1j*loc.vb@e)*vh[i,loc.vt];z=np.exp(1j*loc.qb@e)*qh[i,loc.qt];Xr,Zr=loc.hess(w.real,z.real);Xi,Zi=loc.hess(w.imag,z.imag);X=Xr+1j*Xi;Z=Zr+Zi
        one=two=0.
        for m,l in enumerate(sites):
            kin=2*np.pi*np.array(l)/M;kout=kin+e;gp=G[lookup[tuple((a+b)%M for a,b in zip(l,k))]];g=G[m]
            xx=loc.symbol(X,kin,kout);zz=loc.symbol(Z,kin,kin)
            one+=.5*np.trace(g@zz).real;two-=.5*np.trace(gp@xx@g@xx.conj().T).real
        td+=factor*one;bb+=factor*two
        print('prior Fourier pair',k,'multiplicity',factor,'tadpole',factor*one,'bubble',factor*two,flush=True)
    xx=np.zeros(ch.E+1);xx[ch.free]=v.ravel();l=xx[ch.l1]+xx[ch.l2];r=xx[ch.r];haar=np.sum(v*v)/3+4*np.sum((l*r).mean(1)-l.mean(1)*r.mean(1))
    return td,bb,haar,td+bb+haar

def run():
    # Exact previous finite high-momentum diagnostic as independent control.
    ch=Chart(2);first=Inner(ch);q=t.zeros((16,4,3));q[:,1,2]=t.tensor([(-1.)**x[0] for x in product(range(2),repeat=4)])
    prior=gamma(first,q);print('control',prior,flush=True);assert abs(prior[-1]+54.017658730158686)<1e-8
    # Transport the literal next-stage linear saddle, including gauge aliases.
    outer=ch;inner=Inner(Chart(4));N1=256
    def kernel(X):
        inp=X.toarray().reshape(N1,4,-1);y=apply(inner.K,inp,4).reshape(outer.E,-1)
        return fft((outer.U.T@y).reshape(16,45,-1),2)
    H=kernel(outer.U[:,:45]);B=kernel(outer.V[:,:4]);y=tapply(t.from_numpy(-np.linalg.solve(H,B)),q,2);u=outer.jets(zeros(y),zeros(q))[0]
    prev=gamma(inner,u);print('transported previous Gamma2',prev,flush=True)
    # Actual second-shell coefficient from committed alternating producer.
    shell=-52.06769537035787;print('cumulative finite Gamma2',prev[-1]+shell,flush=True)
    print('PASS original finite control and previous Gamma transport; no low-p or AF sign',flush=True)
if __name__=='__main__':run()
