"""Independent finite-node controls for the rank-45 compressed receiver."""
from itertools import product
from fractions import Fraction
import numpy as np
from ym_outer_rank45 import outer_rank45, PLANES


def reference(L,k,w):
    # Dense independently assembled curvature and constraint matrices; small L only.
    n=np.array(list(product(range(L),repeat=4))); p=(k+2*np.pi*n)/L
    F=np.zeros((6*len(n),4*len(n)),complex)
    for j,x in enumerate(p):
        a=np.exp(1j*x)-1
        for h,(i,l) in enumerate(PLANES):
            F[6*j+h,4*j+l]=a[i]*np.sqrt(w[h]);F[6*j+h,4*j+i]=-a[l]*np.sqrt(w[h])
    # Use independent per-alias SVD, avoiding an expensive full dense SVD.
    P=np.zeros((6*len(n),6*len(n)),complex)
    for j in range(len(n)):
        u,s,_=np.linalg.svd(F[6*j:6*j+6,4*j:4*j+4],full_matrices=False)
        q=u[:,s>1e-12];P[6*j:6*j+6,6*j:6*j+6]=q@q.conj().T
    def constraints(l, pp, ix):
        x=p[ix];s=np.exp(1j*x[:,:,None]*np.arange(l)).sum(axis=2)/l
        q=s.prod(axis=1)[:,None]*np.stack([s[:,i]*s[:,j] for i,j in PLANES],axis=1)/np.sqrt(w)
        B=np.zeros((6,len(n)*6),complex)
        for a,j in enumerate(ix): B[:,6*j:6*j+6]=np.diag(q[a])
        return B
    def proj(B):
        U,s,_=np.linalg.svd(P@B.conj().T,full_matrices=False)
        Q=U[:,s>1e-12];return Q@Q.conj().T
    old=proj(np.concatenate([constraints(L//2,(k+2*np.pi*np.array(b))/2,np.where(np.all(n%2==b,axis=1))[0]) for b in product(range(2),repeat=4)]))
    new=proj(constraints(L,k,np.arange(len(n))))
    D=old-new; A=P-old; C=np.eye(len(P))-P+new
    d=np.diag(D).real.reshape(-1,6).sum(axis=0)
    J=(D.conj()*(C-A)).real.reshape(len(n),6,len(n),6).sum(axis=(0,2))
    return d/L**4,J/L**4


def main():
    n=0; w=np.array([1.,1.3,.9,1.1,.8,1.4]); k=np.array([.17,.41,.9,1.3])
    for L in (2,4):
        for p in (np.zeros(4),k):
            d,J=outer_rank45(L,p,w);a,b=reference(L,p,w)
            assert np.max(abs(d-a))<1e-10;assert np.max(abs(J-b))<1e-10;n+=2
    expected=['15/32','46/105','46/105','5/12','839/1680','15/32','15/32','107/240','839/1680','15/32','15/32','107/240','25/48','59/120','59/120','15/32']
    for b,x in zip(product(range(2),repeat=4),expected):
        d,_=outer_rank45(2,np.pi*np.array(b),np.ones(6));assert abs(d[0]-float(Fraction(x)))<1e-12;n+=1
    d,J=outer_rank45(4,np.zeros(4),np.ones(6));assert abs(d[0]-15/512)<1e-12;assert abs(J[0,0]-77/9216)<1e-12;n+=2
    for L in (2,4,8,16):
        d,J=outer_rank45(L,k,w)
        for i in range(6):
            h=1e-5*np.eye(6)[i];a,_=outer_rank45(L,k,w*np.exp(h));b,_=outer_rank45(L,k,w*np.exp(-h))
            assert np.max(abs((a-b)/2e-5-J[:,i]))*L**4<1e-7;n+=1
        a,b=outer_rank45(L,k+2*np.pi*np.eye(4)[0],w);assert np.max(abs(a-d))*L**4<1e-8;assert np.max(abs(b-J))*L**4<1e-8;n+=2
        a,b=outer_rank45(L,np.array([1e-16,0.,0.,0.]),w);assert abs(a.sum()*L**4-45)<1e-8;n+=1
    print(n,'finite numerical assertions PASS; L=16, nonzero momentum 1e-16')

if __name__=='__main__':main()
