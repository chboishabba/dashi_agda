"""BA36-38: mixed-history horizontal cancellation in flat geometry.
Integer dyadic reconstruction and numerical linear solves; not a Wilson gap test.
The nonsymmetric matrices are synthetic commutator controls, not sampled action Hessians.
"""
from itertools import product
import numpy as np
from scipy import sparse as sp
from scipy.sparse.linalg import spsolve, eigsh
from scipy.sparse.csgraph import dijkstra
from check_ym_p408_joint_history_rg import add, treeword, rev, path, face, fill, accumulate, clean
from collections import Counter


def matrix(rows,n,m):
    return sp.coo_matrix(([v for _,_,v in rows],([i for i,_,_ in rows],[j for _,j,_ in rows])),shape=(n,m),dtype=np.int64).tocsr()


def step(L):
    sites=list(product(range(L),repeat=3)); links=[(x,i) for x in sites for i in range(3)]; ix={e:i for i,e in enumerate(links)}
    roots=list(product(range(0,L,2),repeat=3)); coarse=[(x,i) for x in roots for i in range(3)]; ci={e:i for i,e in enumerate(coarse)}
    faces=[(x,i,j) for x in sites for i,j in ((0,1),(0,2),(1,2))]; fi={p:i for i,p in enumerate(faces)}
    tree=set(); piv=set()
    for x in roots:
        for off in product(range(2),repeat=3):
            w=treeword(off)
            if w:
                y,_=path(x,w[:-1],L);tree.add((y,w[-1][0]))
        for i in range(3):piv.add((add(x,i),i))
    rel=[e for e in links if e not in tree|piv]
    C=matrix([(fi[p],ix[e],v) for p in faces for e,v in face(*p,L).items()],len(faces),len(links))
    Arows=[]; Prows=[]; Rrows=[]; count=0
    for e in links:
        x,i=e
        if e not in tree and x[i]%2==1:Prows.append((ix[e],ci[tuple(v-v%2 for v in x),i],1))
    for (x,i),j in ci.items():
        for off in product(range(2),repeat=3):
            y=tuple((v+d)%L for v,d in zip(x,off))
            Arows.extend([(j,ix[y,i],1),(j,ix[tuple(v%L for v in add(y,i)),i],1)])
    for j,(x,i) in enumerate(rel):
        root=tuple(v-v%2 for v in x);off=tuple(v%2 for v in x);y=add(x,i);cross=off[i]==1
        target=add(root,i,2) if cross else root;dest=tuple(v-b for v,b in zip(y,target))
        w=treeword(off)+[(i,1)]+rev(treeword(dest))+(rev([(i,1)]*2) if cross else [])
        end,raw=path(root,w,L);r=fill(root,w,L);z=Counter()
        for p,v in r.items():accumulate(z,face(*p,L),v);Rrows.append((j,fi[p],v))
        assert end==root and clean(raw)==clean(z);count+=1
    A=matrix(Arows,len(coarse),len(links));P=matrix(Prows,len(links),len(coarse));E=matrix([(ix[e],i,1) for i,e in enumerate(rel)],len(links),len(rel));R=matrix(Rrows,len(rel),len(faces));J=8*E-P@(A@E)
    for expr in (A@P-8*sp.eye(len(coarse),dtype=np.int64),A@J,R@C@J-8*sp.eye(len(rel),dtype=np.int64)):
        expr.eliminate_zeros();assert expr.nnz==0;count+=1
    return C,A,P,J,count


def geometry(L,depth):
    C,A,P,J,count=step(L);B=J;avg=A;piv=P
    for k in range(1,depth):
        _,a,p,j,c=step(L//2**k);count+=c
        B=sp.hstack([B,piv@j],format='csr');piv=piv@p;avg=a@avg
    z=avg@B;z.eliminate_zeros();assert z.nnz==0;count+=1
    z=avg@piv-8**depth*sp.eye(piv.shape[1],dtype=np.int64);z.eliminate_zeros();assert z.nnz==0;count+=1
    return C,B/8,piv.astype(float),count


def joint(C,J,P,M):
    n,k=J.shape;Id=sp.eye(n,format='csr');r=P.shape[1];maps=[J if t%2==0 else Id for t in range(M)];sizes=[a.shape[1] for a in maps]
    D=sp.block_diag([C@a for a in maps],format='csr');Q=sp.block_diag([C@P for _ in range(M)],format='csr')
    # Coarse q on an even slice also moves its following odd reference. Use common coarse q labels.
    embed=sp.kron(sp.eye(M//2,format='csr'),np.array([[1.],[1.]]),format='csr');embed=sp.kron(embed,sp.eye(r,format='csr'),format='csr');Q=Q@embed
    T=[];Tq=[]
    for t in range(M):
        row=[sp.csr_matrix((n,d)) for d in sizes];row[t]=-maps[t];row[(t+1)%M]=maps[(t+1)%M];T.append(sp.hstack(row))
        row=[sp.csr_matrix((n,r)) for _ in range(M)];row[t]=-P;row[(t+1)%M]=P;Tq.append(sp.hstack(row))
    D=sp.vstack([D,*T],format='csr');Q=sp.vstack([Q,sp.vstack(Tq)@embed],format='csr')
    H=(D.T@D).tocsr();B=(D.T@Q).tocsr();lam=eigsh(H,k=1,which='SA',return_eigenvectors=False,tol=1e-8)[0];assert lam>0
    b=B[:,0].toarray().ravel();h=spsolve(H,b);assert np.linalg.norm(H@h-b)<1e-9
    ell=Q[:,0].toarray().ravel()-D@h;assert np.linalg.norm(D.T@ell)<1e-9
    k0=float(Q[:,0].multiply(Q[:,0]).sum());schur=k0-b@h;assert abs(ell@ell-schur)<1e-8;assert schur>=-1e-9
    # A synthetic skew part on actual graph checks the nonsymmetric weighted inverse argument.
    adj=H.copy();adj.setdiag(0);adj.eliminate_zeros();adj.data[:]=1
    idx=np.flatnonzero(abs(b)>1e-12);assert len(idx)>0
    dist=dijkstra(adj,directed=False,indices=idx,unweighted=True,min_only=True);dist[~np.isfinite(dist)]=0
    tri=sp.triu(H,k=1,format='csr');Msk=H+.1*(tri-tri.T);row=max(float(np.max(np.asarray(abs(Msk).sum(0)))),float(np.max(np.asarray(abs(Msk).sum(1)))))
    gamma=np.log1p(lam/(4*row));w=np.exp(gamma*dist);hs=spsolve(Msk,b)
    assert np.linalg.norm(Msk@hs-b)<1e-9
    assert np.linalg.norm(w*hs)<=2*np.linalg.norm(w*b)/lam+1e-8
    print('joint variables',H.shape[0],'lambda_min',lam,'horizontal cancellation',np.linalg.norm(D.T@ell),'Schur',schur,'weighted skew inverse ratio',np.linalg.norm(w*hs)*lam/np.linalg.norm(w*b),flush=True)
    return 8


if __name__=='__main__':
    n=0
    for L,J in ((4,1),(8,2)):
        C,B,P,c=geometry(L,J);n+=c
        print('L',L,'depth',J,'relative per even slice',B.shape[1],flush=True)
        n+=joint(C,B,P,4)
    print('PASS',n,'assertions (exact integer geometry plus numerical quadratic controls)')
