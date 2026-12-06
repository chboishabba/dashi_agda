#!/usr/bin/env python3
"""Actual SU(2) native dyadic one-loop directional Hessian at identity.
Floating finite-torus diagnostic, not an enclosure or beta-function proof.
Coordinates are quaternion vector parts; s=sum(1-real plaquette).
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
os.environ.setdefault('OMP_NUM_THREADS','1')
import numpy as np
from itertools import product
from scipy.sparse import coo_matrix
from scipy.linalg import cho_factor, cho_solve

def qmul(a,b):
    out=np.zeros_like(a)
    for i in range(3):
        for j in range(3-i):
            x,y=a[:,i],b[:,j]
            out[:,i+j,0]+=x[:,0]*y[:,0]-np.sum(x[:,1:]*y[:,1:],axis=1)
            out[:,i+j,1:]+=x[:,:1]*y[:,1:]+y[:,:1]*x[:,1:]+np.cross(x[:,1:],y[:,1:])
    return out

def run(M):
    L=2*M; sites=list(product(range(L),repeat=4)); edges=[(x,i) for x in sites for i in range(4)]; idx={e:j for j,e in enumerate(edges)}
    def step(x,i):return tuple((v+(k==i))%L for k,v in enumerate(x))
    ps=np.array([[idx[x,i],idx[step(x,i),j],idx[step(x,j),i],idx[x,j]] for x in sites for i in range(4) for j in range(i+1,4)])
    signs=np.array([1,1,-1,-1]); P=len(ps); E=len(edges)
    D=coo_matrix((np.tile(signs,P),(np.repeat(np.arange(P),4),ps.ravel())),shape=(P,E)).tocsr()
    tree=np.array([x[i]%2==0 and all(x[j]%2==0 for j in range(i+1,4)) for x,i in edges])
    selected=np.array([x[i]%2==1 and all(x[j]%2==0 for j in range(4) if j!=i) for x,i in edges]); free=np.flatnonzero(~(tree|selected)); fixed=np.flatnonzero(selected)
    assert tree.sum()==15*M**4 and len(fixed)==4*M**4 and len(free)==45*M**4
    H=(D[:,free].T@D[:,free]).toarray().astype(float); fac=cho_factor(H); G=cho_solve(fac,np.eye(len(free))); assert np.max(np.abs(H@G-np.eye(len(free))))<1e-10
    fmap=np.full(E,-1);fmap[free]=np.arange(len(free)); local=fmap[ps]; n=len(free)
    def calc(name,field):
        v=np.zeros(E);v[fixed]=[field(tuple(a//2 for a in edges[e][0]),edges[e][1]) for e in fixed];v[free]=-cho_solve(fac,np.asarray(D[:,free].T@(D@v)))
        assert np.max(np.abs(D[:,free].T@(D@v)))<1e-10
        # All directions along one color; D^3 s[v,v]=0 by color symmetry.
        val=v[ps]; q=[]; dq=[]; ddq=[]
        for l in range(4):
            z=val[:,l]; sg=signs[l]; a=np.zeros((P,3,4));a[:,0,0]=1;a[:,1,3]=sg*z;a[:,2,0]=-z*z/2;q.append(a)
            first=[];second=[]
            for c in range(3):
                x=np.zeros_like(a);x[:,0,c+1]=sg
                if c==2:x[:,1,0]=-z
                first.append(x);row=[]
                for d in range(3):
                    y=np.zeros_like(a)
                    if c==d:y[:,0,0]=-1;y[:,2,0]=-z*z*(0.5+(c==2))
                    row.append(y)
                second.append(row)
            dq.append(first);ddq.append(second)
        # H0, H1, H2 jets in free group coordinates.
        rows=[[[] for _ in range(3)] for _ in range(3)];cols=[[[] for _ in range(3)] for _ in range(3)]; data=[[[] for _ in range(3)] for _ in range(3)]; tr2=0.;err0=0.
        for l in range(4):
            for m in range(4):
                mask=(local[:,l]>=0)&(local[:,m]>=0); rr=local[mask,l];cc=local[mask,m]
                for c in range(3):
                    for d in range(3):
                        fs=q.copy()
                        if l==m:fs[l]=ddq[l][c][d]
                        else:fs[l]=dq[l][c];fs[m]=dq[m][d]
                        z=-qmul(qmul(qmul(fs[0],fs[1]),fs[2]),fs[3])[:,:,0]
                        err0=max(err0,np.max(np.abs(z[:,0]-(signs[l]*signs[m] if c==d else 0))))
                        if c==d:tr2+=np.dot(G[cc,rr],2*z[mask,2])
                        if np.any(z[mask,1]):rows[c][d].extend(rr);cols[c][d].extend(cc);data[c][d].extend(z[mask,1])
        assert err0<1e-12
        tr11=0.
        for c in range(3):
            for d in range(3):
                J=coo_matrix((data[c][d],(rows[c][d],cols[c][d])),shape=(n,n)).tocsr()
                if J.nnz:
                    # J_dc=J_cd^T by mixed derivative symmetry.
                    X=J@G; Y=J.T@G; tr11+=np.sum(X*Y.T)
        haar=-np.dot(v[free],v[free]); one=.5*(tr2-tr11)+haar
        result=dict(name=name,tree_energy=float(np.dot(D@v,D@v)),trace_H2=float(tr2),trace_H1_squared=float(tr11),haar=float(haar),one_loop_hessian=float(one))
        print(M,result,flush=True);return result
    gauge=calc('pure_gauge',lambda x,i: ((-1.)**((x[0]+(i==0))%2))-(-1.)**x[0]);assert abs(gauge['one_loop_hessian'])<1e-7
    wave=calc('transverse',lambda x,i:(-1.)**x[0] if i==1 else 0.)
    flat=calc('constant',lambda x,i:1. if i==1 else 0.)
    print('PASS',M,flush=True)
if __name__=='__main__':run(2)
