"""BR319 SBP tensor complex and pointwise magnetic SAT no-go.
This grid's ker(div)/im(curl) has three retained harmonic modes.
These numerical rank checks are not an arbitrary-grid native proof.
"""
import argparse
import numpy as np
from scipy.sparse import bmat,csr_matrix,eye,kron
import check_hopf369_br312_conformal_adm_sbp as em

def build(n):
    dx=3/(n-1);d,_=em.sbp(n,dx);i=eye(n,format='csr')
    x=kron(kron(csr_matrix(d),i),i,format='csr')
    y=kron(kron(i,csr_matrix(d)),i,format='csr')
    z=kron(kron(i,i),csr_matrix(d),format='csr')
    O=csr_matrix((n**3,n**3))
    C=bmat([[x,y,z]],format='csr')
    K=bmat([[O,-z,y],[z,O,-x],[-y,x,O]],format='csr')
    return C,K

def run(n):
    C,K=build(n);N=n**3
    closure=abs(C@K).max()
    assert closure<1e-12
    rankC=np.linalg.matrix_rank(C.toarray(),tol=1e-9)
    rankK=np.linalg.matrix_rank(K.toarray(),tol=1e-9)
    assert rankC==N-1,(n,rankC,N)
    assert rankK==3*N-rankC-3,(n,rankK,3*N-rankC-3)
    d,_=em.sbp(n,3/(n-1)); _,_,vh=np.linalg.svd(d.T);l=vh[-1];r=np.ones(n)/np.sqrt(n)
    harmonics=[]
    for axis in range(3):
        parts=[l,l,l];parts[axis]=r
        v=np.einsum('i,j,k->ijk',*parts).ravel()
        column=np.zeros(3*N);column[axis*N:(axis+1)*N]=v
        harmonics.append(column)
    H=np.column_stack(harmonics)
    assert np.max(abs(C@H))<1e-11
    assert np.max(abs(K.T@H))<1e-11
    assert np.linalg.matrix_rank(H)==3
    assert np.max(abs(H.T@H-np.eye(3)))<1e-11
    boundary=np.zeros((n,n,n),bool)
    for axis in range(3):
        idx=[slice(None)]*3;idx[axis]=0;boundary[tuple(idx)]=1
        idx[axis]=-1;boundary[tuple(idx)]=1
    selected=np.flatnonzero(np.tile(boundary.ravel(),3))
    colnorm=np.asarray(C.power(2).sum(axis=0)).ravel()
    assert np.min(colnorm[selected])>0
    # Every boundary column C e_j is nonzero. Hence diagonal magnetic
    # penalty S with C S=0 for all inputs forces S=0.
    rng=np.random.default_rng(319);coeff=np.zeros(3*N)
    coeff[selected]=rng.uniform(.1,1.,size=len(selected))
    bad=C@np.diag(coeff)
    assert np.max(abs(bad))>0
    print('BR319',n,'rank C',rankC,'rank curl',rankK,'dim ker C',3*N-rankC,
          'harmonic cokernel',3*N-rankC-rankK,'explicit modes',
          np.max(abs(C@H)),np.max(abs(K.T@H)),'C curl',closure,
          'boundary magnetic columns',len(selected),
          'minimal divergence column norm',np.min(colnorm[selected])**.5,
          'wrong diagonal penalty',np.max(abs(bad)),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=4)
    a=p.parse_args();run(a.n)
