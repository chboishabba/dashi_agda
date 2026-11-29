"""BR320 retained harmonic ports of BR316's projected magnetic increment.
On the finite SBP cube: ker div = image curl + 3 harmonic flux ports.
Global pseudoinverse and dense curl witness are diagnostic only.
"""
import argparse
import numpy as np
from scipy.linalg import lstsq
import check_hopf369_br312_conformal_adm_sbp as em
import check_hopf369_br316_divfree_energy_projection as projowner
from check_hopf369_br319_harmonic_cokernel import build

def harmonic(n,D):
    _,_,vt=np.linalg.svd(D.T);l=vt[-1];r=np.ones(n)/np.sqrt(n);N=n**3
    H=[]
    for axis in range(3):
        a=[l,l,l];a[axis]=r
        v=np.einsum('i,j,k->ijk',*a).ravel()
        z=np.zeros(3*N);z[axis*N:(axis+1)*N]=v
        H.append(z)
    return np.column_stack(H)

def flat(a):return np.concatenate([a[...,i].ravel() for i in range(3)])

def run(n):
    D,h,k,W,E,B=em.setup(n,'manufactured')
    C,K=build(n);H=harmonic(n,D)
    assert np.max(abs(C@H))<1e-12 and np.max(abs(K.T@H))<1e-12
    P,div,rank=projowner.project_factory(D,k,W)
    _,raw,*_=em.rhs(D,h,k,E,B)
    projected=P(raw);v=flat(projected)
    cochain=H.T@v
    curlpart=v-H@cochain
    assert np.max(abs(C@curlpart))<1e-10 and np.max(abs(H.T@curlpart))<1e-10
    # Preserve all three signed harmonic ports; a curl alone cannot
    # reproduce an arbitrary divergence-free projected increment.
    A=K.toarray()
    x,_,_,_=lstsq(A,curlpart,cond=1e-11,lapack_driver='gelsy')
    representation=np.max(abs(A@x-curlpart))
    assert representation<2e-10
    harmonic_not_curl=np.linalg.norm(A@lstsq(A,H[:,0],cond=1e-11,lapack_driver='gelsy')[0]-H[:,0])
    assert harmonic_not_curl>.9
    print('BR320',n,'div original SAT',np.max(abs(div(raw))),
          'div BR316 projected',np.max(abs(C@v)),
          'harmonic port signed',cochain.tolist(),
          'curl remainder error',representation,
          'missing harmonic witness',harmonic_not_curl,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=4);run(p.parse_args().n)
