#!/usr/bin/env python3
"""Actual native averaged SU2 one-loop jets; finite floating diagnostics only."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
os.environ.setdefault('OMP_NUM_THREADS','1')
import numpy as np
from itertools import product, combinations
from scipy.linalg import cho_factor, cho_solve
import jax
jax.config.update('jax_enable_x64',True)
import jax.numpy as j


def bch(x,y):
    a,b,c=x; d,e,f=y; h=j.cross(a,d)
    return a+d,b+e+h,c+f+j.cross(a,e)+j.cross(b,d)+(j.cross(a,h)-j.cross(d,h))/3


def run(M=2,case="all"):
    L=2*M; axes=range(4); sites=list(product(range(L),repeat=4)); blocks=list(product(range(M),repeat=4)); offsets=list(product(range(2),repeat=4))
    edges=[(x,i) for x in sites for i in axes]; ids={e:k for k,e in enumerate(edges)}; coarse=[(x,i) for x in blocks for i in axes]; ci={e:k for k,e in enumerate(coarse)}
    def step(x,i):return tuple((a+(k==i))%L for k,a in enumerate(x))
    def tree(x,i):return x[i]%2==0 and all(x[k]%2==0 for k in range(i+1,4))
    def pivot(x,i):return x[i]%2==1 and all(x[k]%2==0 for k in axes if k!=i)
    free=[k for k,(x,i) in enumerate(edges) if not(tree(x,i) or pivot(x,i))]; n=len(free); E=len(edges); C=len(coarse)
    assert n==45*M**4
    cross=np.array([ci[tuple(a//2 for a in x),i] if x[i]%2 else C for x,i in edges]);
    left1=[];left2=[];right=[]
    for b,i in coarse:
        l1=[];l2=[];r=[]
        for p in offsets:
            x=tuple(2*a+t for a,t in zip(b,p));y=step(x,i)
            l1.append(ids[x,i]);l2.append(ids[y,i] if p[i]==0 else E);r.append(ids[y,i] if p[i] else E)
        left1.append(l1);left2.append(l2);right.append(r)
    l1,l2,r=map(np.array,(left1,left2,right));
    faces=np.array([[ids[x,i],ids[step(x,i),k],ids[step(x,k),i],ids[x,k]] for x in sites for i,k in combinations(axes,2)])
    D=np.zeros((len(faces),E));
    for k,sgn in enumerate((1,1,-1,-1)):D[np.arange(len(faces)),faces[:,k]]+=sgn
    R=np.zeros((E+1,n));R[free,np.arange(n)]=1
    avg=(R[l1]+R[l2]+R[r]).mean(axis=1)
    J=np.eye(C+1)[cross,:C];A=D@(R[:E]-J@avg);B=D@J;H=A.T@A; fac=cho_factor(H);G=cho_solve(fac,np.eye(n))
    assert np.max(abs(H@G-np.eye(n)))<1e-10
    print('M',M,'H spectrum',np.linalg.eigvalsh(H)[[0,-1]],flush=True)
    def action(v,q):
        x=j.zeros((E+1,3)).at[np.array(free)].set(v); z=j.zeros_like(x)
        lx=bch((x[l1],z[l1],z[l1]),(x[l2],z[l2],z[l2]));rx=(x[r],z[r],z[r]);qq=tuple(a[:,None,:] for a in (-q,j.zeros_like(q),j.zeros_like(q)))
        w1=q-j.mean(lx[0]+rx[0],axis=1); wz=j.zeros_like(w1)
        def res(w):
            ww=tuple(a[:,None,:] for a in w)
            return bch(bch(bch(lx,ww),rx),qq)
        w2=-j.mean(res((w1,wz,wz))[1],axis=1)
        w3=-j.mean(res((w1,w2,wz))[2],axis=1)
        wp=tuple(j.concatenate((a,j.zeros((1,3))),axis=0)[cross] for a in (w1,w2,w3))
        u=bch((x[:E],z[:E],z[:E]),wp)
        fs=[tuple(sgn*a[faces[:,k]] for a in u) for k,sgn in enumerate((1,1,-1,-1))]
        f1,f2,f3=bch(bch(bch(fs[0],fs[1]),fs[2]),fs[3]);norm=j.sum(f1*f1,axis=1)
        return j.stack((j.sum(norm)/2,j.sum(f1*f2),j.sum(f1*f3)+j.sum(f2*f2)/2-j.sum(norm*norm)/24))
    @jax.jit
    def batch(v,q,dirs):
        def gs(x):return jax.jacrev(action,0)(x,q)
        return jax.vmap(lambda d:jax.jvp(gs,(v,),(d,))[1])(dirs)
    chunk=16
    def matrix(v,q,colour):
        result=[]
        for k in range(0,n,chunk):
            ds=np.zeros((chunk,n,3));m=min(chunk,n-k);ds[np.arange(m),k+np.arange(m),colour]=1
            result.append(np.asarray(batch(v,q,ds))[:m])
        return np.concatenate(result,axis=0)
    def calc(name,field):
        q=np.zeros((C,3));q[:,2]=[field(b,i) for b,i in coarse];v=np.zeros((n,3));v[:,2]=-cho_solve(fac,A.T@(B@q[:,2]));f=A@v[:,2]+B@q[:,2]
        assert np.max(abs(A.T@f))<1e-10
        grad3=np.asarray(jax.grad(lambda x:action(x,q)[1])(j.array(v)));assert np.max(abs(grad3))<1e-10
        X=matrix(v,q,0)
        assert np.max(abs(X[:,0,:,0]-H))<1e-10
        H1=X[:,1,:,1]; H2x=X[:,2,:,0];H2z=-.5*A.T@(f[:,None]**2*A)
        if M==1:
            Z=matrix(v,q,2);assert np.max(abs(Z[:,2,:,2]-H2z))<1e-10
        assert np.max(abs(H1+H1.T))<1e-10
        assert np.max(abs(H2x-H2x.T))<1e-10 and np.max(abs(H2z-H2z.T))<1e-10
        tr2=np.sum(G*(2*H2x+H2z).T);tr11=2*np.trace(G@H1@G@H1.T)
        xv=R@v[:,2];lv=xv[l1]+xv[l2];rv=xv[r]
        pivot2=4*np.sum((lv*rv).mean(axis=1)-lv.mean(axis=1)*rv.mean(axis=1))
        haar2=np.sum(v*v)/3+pivot2
        gamma2=.5*tr2-.25*tr11+haar2
        sigma=np.sum((A@G)*A,axis=1)
        rep2=(8-6*3)*np.dot(sigma,f*f)/24
        adjoint_per_CA=(gamma2+6*3*np.dot(sigma,f*f)/24)/8
        assert abs(gamma2-(8*adjoint_per_CA-6*3*np.dot(sigma,f*f)/24))<1e-10
        s=np.asarray(action(j.array(v),j.array(q)))
        assert abs(s[0]-np.dot(f,f)/2)<1e-9 and abs(s[1])<1e-10
        assert abs(s[2]+np.sum(f**4)/24)<1e-9
        print(name,'S2',s[0],'det_tadpole',.5*tr2,'det_bubble',-.25*tr11,'haar',haar2,'Gamma2',gamma2,'direct_trace',rep2,'adjoint_per_CA',adjoint_per_CA,flush=True)
        return gamma2
    if M>1 and case in ('all','gauge'):
        a=calc('pure_gauge',lambda x,i:((-1.)**(x[0]+(i==0)))-(-1.)**x[0]);assert abs(a)<1e-8
    if M>1 and case in ('all','transverse'):
        calc('transverse',lambda x,i:(-1.)**x[0] if i==1 else 0.)
    if case in ('all','constant'):calc('constant',lambda x,i:1. if i==1 else 0.)
    print('PASS finite full averaged one-loop jets',M,flush=True)
if __name__=='__main__':
    import sys
    run(int(sys.argv[1]) if len(sys.argv)>1 else 2,sys.argv[2] if len(sys.argv)>2 else "all")
