"""Exact prescribed-clock Taylor-series observability of rational polynomial
centres on one certified slab. Does NOT replace the true Fourier/retarded
operator; requires separate interval gap to lift from polynomial balls.

U'(t)=A(t)U(t), U(0)=I, t=lo+h*s:
(k+1) U_{k+1} = h sum_{j=0}^{min(k,degree)} A_j U_{k-j}.
The output Taylor coefficient is O U_k, NOT the artificial V'=V A.
Full modular rank => full Q-rank for the exact rational centre.
"""
import numpy as np
from scipy.sparse import csr_matrix

def extend_basis(rows,basis,p):
    before=len(basis)
    for row in rows:
        v=np.asarray(row,dtype=np.int64).copy()%p
        for k,pivot in basis.items():
            fac=int(v[k])
            if fac:v=(v-fac*pivot)%p
        for k in range(len(v)):
            if v[k]:
                v=v*pow(int(v[k]),-1,p)%p
                basis[k]=v
                break
    return len(basis)-before

def prescribed_clock_jets(A_coeff,observer,p=65537,h_num=1,h_den=100,steps=50,checkpoint=None):
    n=A_coeff[0].shape[0]
    if not (0<steps<p and h_den%p and all(a.shape==(n,n) for a in A_coeff)):
        raise ValueError('invalid rational Taylor family')
    O=np.asarray(observer,dtype=np.int64)%p
    if O.ndim!=2 or O.shape[1]!=n:raise ValueError('observer shape')
    h=h_num*pow(h_den,-1,p)%p
    U={0:np.eye(n,dtype=np.int64)}
    basis={};progress=[];degree=len(A_coeff)-1
    for k in range(steps+1):
        fresh=extend_basis((O@U[k])%p,basis,p)
        progress.append((k,len(basis),fresh))
        if checkpoint:checkpoint(progress)
        if len(basis)==n or k==steps:break
        acc=np.zeros((n,n),dtype=np.int64)
        for j in range(min(k,degree)+1):
            acc=(acc+(A_coeff[j]@U[k-j])%p)%p
        U[k+1]=acc*(h*pow(k+1,-1,p)%p)%p
        if k>=degree:del U[k-degree]
    return dict(prime=p,dimension=n,rank=len(basis),progress=progress,
      status='EXACT_RATIONAL_CENTRE_FIXED_CLOCK_OBSERVABLE' if len(basis)==n
             else 'FIXED_CLOCK_JET_RANK_INCOMPLETE',
      limitation='No original unrounded Fourier singular gap, delayed history, nonlinear stability or physical-source admission')

def fixture():
    A=[csr_matrix(np.array([[0,1],[0,0]],dtype=np.int64))]
    O=np.array([[1,0]],dtype=np.int64)
    a=prescribed_clock_jets(A,O,h_den=1,steps=3)
    assert a['rank']==2 and a['progress'][1][1]==2
    b=prescribed_clock_jets([csr_matrix(np.zeros((2,2),dtype=np.int64))],O,h_den=1,steps=2)
    assert b['rank']==1
    print('PASS fixed-clock rational Taylor observation and dark-mode refusal')
if __name__=='__main__':fixture()
