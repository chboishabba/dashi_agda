"""BA33-35: actual spatial dyadic tangent and simultaneous history incidence.
Exact integer path-filling identities and numerical quadratic diagnostics only.
Not a nonlinear Wilson ensemble, a continuum gap, or a proof of the chart estimate.
"""
import itertools as it
from collections import Counter
import numpy as np
from scipy import sparse as sp
from scipy.sparse.linalg import eigsh, spsolve


def add(x,i,s=1):return tuple(v+s*(j==i) for j,v in enumerate(x))
def treeword(x):return [(i,1) for i,v in enumerate(x) for _ in range(v)]
def rev(w):return [(i,-s) for i,s in w[::-1]]
def path(x,w,L):
    c=Counter()
    for i,s in w:
        y=add(x,i,s);b=x if s==1 else y
        c[(tuple(v%L for v in b),i)]+=s;x=y
    return x,c

def face(x,i,j,L):
    _,c=path(x,[(i,1),(j,1),(i,-1),(j,-1)],L);return c

def accumulate(c,b,k=1):
    for e,v in b.items():c[e]+=k*v

def clean(c):return {e:v for e,v in c.items() if v}

def fill(x,w,L):
    """Sort step axes by adjacent swaps, then cancel opposite steps; record faces."""
    a=list(w);rows=Counter()
    for p in range(len(a)):
        for j in range(len(a)-1-p):
            if a[j][0]<=a[j+1][0]:continue
            z,_=path(x,a[:j],L);i,s=a[j];k,t=a[j+1]
            # old path i,k vs swapped k,i. Positive face orientation min,max.
            b=z
            if s<0:b=add(b,i,-1)
            if t<0:b=add(b,k,-1)
            rows[(tuple(v%L for v in b),k,i)]-=s*t
            a[j],a[j+1]=a[j+1],a[j]
    assert all(sum(s for k,s in a if k==i)==0 for i in range(3))
    return rows


def geometry(L):
    sites=list(it.product(range(L),repeat=3));links=[(x,i) for x in sites for i in range(3)];ix={e:k for k,e in enumerate(links)}
    roots=list(it.product(range(0,L,2),repeat=3));coarse=[(x,i) for x in roots for i in range(3)];ci={e:k for k,e in enumerate(coarse)}
    faces=[(x,i,j) for x in sites for i,j in ((0,1),(0,2),(1,2))];fi={e:k for k,e in enumerate(faces)}
    tree=set();pivot=set()
    for x in roots:
        for off in it.product(range(2),repeat=3):
            w=treeword(off)
            if w:
                y,_=path(x,w[:-1],L);tree.add((y,w[-1][0]))
        for i in range(3):pivot.add((add(x,i),i))
    rel=[e for e in links if e not in tree|pivot];ri={e:k for k,e in enumerate(rel)}
    assert len(tree)==7*len(roots) and len(pivot)==3*len(roots) and len(rel)==14*len(roots)
    C=np.zeros((len(faces),len(links)),dtype=np.int64)
    for p in faces:
        for e,v in face(*p,L).items():C[fi[p],ix[e]]=v
    # Fixed selected straight paths: tree links zero, crossing link = W0 + relative.
    E=np.zeros((len(links),len(rel)),dtype=np.int64);P=np.zeros((len(links),len(coarse)),dtype=np.int64)
    R=np.zeros((len(rel),len(faces)),dtype=np.int64);count=0
    for e in rel:
        x,i=e;root=tuple(v-v%2 for v in x);off=tuple(v%2 for v in x);y=add(x,i);cross=off[i]==1
        target=add(root,i,2) if cross else root;destoff=tuple(v-b for v,b in zip(y,target))
        word=treeword(off)+[(i,1)]+rev(treeword(destoff))+(rev([(i,1)]*2) if cross else [])
        end,raw=path(root,word,L);assert end==root;count+=1
        fillrows=fill(root,word,L);acc=Counter()
        for p,v in fillrows.items():accumulate(acc,face(*p,L),v);R[ri[e],fi[p]]=v
        assert clean(raw)==clean(acc);count+=1
        E[ix[e],ri[e]]=1
    for e in links:
        if e in tree:continue
        x,i=e
        if x[i]%2==1:P[ix[e],ci[(tuple(v-v%2 for v in x),i)]]=1
    # Eight translated length-two paths, tree connectors vanish in this chart.
    A8=np.zeros((len(coarse),len(links)),dtype=np.int64)
    for (root,i),j in ci.items():
        for off in it.product(range(2),repeat=3):
            x=tuple((v+d)%L for v,d in zip(root,off))
            A8[j,ix[x,i]]+=1;A8[j,ix[tuple(v%L for v in add(x,i)),i]]+=1
    assert np.array_equal(A8@P,8*np.eye(len(coarse),dtype=np.int64));count+=len(coarse)**2
    J8=8*E-P@(A8@E) # fixed averaged Q: raw link derivative = J8/8
    assert not np.any(A8@J8);count+=A8.shape[0]*J8.shape[1]
    assert np.array_equal(R@C@J8,8*np.eye(len(rel),dtype=np.int64));count+=len(rel)**2
    row=int(np.max(np.abs(R).sum(1)));col=int(np.max(np.abs(R).sum(0)));cap=row*col
    assert cap>0
    print('L',L,'fine links',len(links),'relative',len(rel),'fill row/column',row,col,'checks',count,flush=True)
    return sp.csr_matrix(C),sp.csr_matrix(J8/8),cap,count


def history(C,J,cap,M):
    """All even relative and odd raw tangent variables, original spacetime squares."""
    N,n=J.shape;E=M//2;Z=sp.csr_matrix((N,n));O=sp.csr_matrix((N,N));Id=sp.eye(N,format='csr')
    # Each even column is J v_t, each odd column is w_t. Retained temporal transports fixed at identity here.
    spatial=sp.block_diag([C@J if t%2==0 else C for t in range(M)],format='csr')
    maps=[J if t%2==0 else Id for t in range(M)]
    sizes=[n if t%2==0 else N for t in range(M)]
    rows=[]
    for t in range(M):
        row=[sp.csr_matrix((N,d)) for d in sizes];row[t]=-maps[t];row[(t+1)%M]=maps[(t+1)%M];rows.append(sp.hstack(row))
    D=sp.vstack([spatial,*rows],format='csr');H=(D.T@D).tocsr()
    # ||v||^2<=cap ||C J v||^2, ||w||^2<=2||w-Jv||^2+2||Jv||^2.
    Jcap=float(np.max(np.asarray(abs(J).sum(0))))*float(np.max(np.asarray(abs(J).sum(1))))
    lower=1/max((1+2*Jcap)*cap,2)
    ev=eigsh(H,k=1,which='SA',return_eigenvectors=False,tol=1e-8)[0]
    assert ev>=lower-1e-9
    # Weighted commutator from actual sparsity graph, not independent edges.
    from scipy.sparse.csgraph import shortest_path
    Adj=H.copy();Adj.setdiag(0);Adj.eliminate_zeros();Adj.data[:]=1
    d=shortest_path(Adj,directed=False,indices=0,unweighted=True);d[~np.isfinite(d)]=0
    off=H.copy();off.setdiag(0);off.eliminate_zeros();row=float(np.max(np.asarray(abs(off).sum(1))))
    gamma=min(.1,np.sqrt(lower/(4*max(row,1))))
    w=np.exp(gamma*d);b=np.zeros(H.shape[0]);b[0]=1;u=spsolve(H,b)
    assert np.linalg.norm(w*u)<=2/lower+1e-8
    print('M',M,'joint variables',H.shape[0],'analytic floor',lower,'min sampled eigenvalue',ev,'weighted inverse',np.linalg.norm(w*u),'gamma',gamma,flush=True)
    return 2

if __name__=='__main__':
    total=0
    for L in (4,6):
        C,J,cap,count=geometry(L);total+=count
        for M in (4,6):total+=history(C,J,cap,M)
    print('PASS total assertions (integer component checks and numerical diagnostics)',total)
