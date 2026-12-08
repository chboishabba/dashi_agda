#!/usr/bin/env python3
"""Original additive curl quotient: finite-node Float64 low-rank receiver.
No directed arithmetic, nonlinear vertex coefficient, or continuum claim.
"""
from itertools import product, combinations
import numpy as np

PLANES=list(combinations(range(4),2))

def fine_projectors(k,w):
    d=np.exp(1j*k)-1
    active=np.max(abs(d),axis=1)>1e-13
    a=d[active];pivot=np.argmax(abs(a),axis=1)
    keep=np.array([[i for i in range(4) if i!=p] for p in pivot],dtype=int).reshape(-1,3)
    D=np.zeros((len(a),6,4),complex)
    for j,(i,l) in enumerate(PLANES):D[:,j,l]=a[:,i];D[:,j,i]=-a[:,l]
    B=np.take_along_axis(D,keep[:,None,:],axis=2)*np.sqrt(w)[None,:,None]
    P=np.zeros((len(k),6,6),complex)
    if len(B):
        BH=B.conj().transpose(0,2,1)
        P[active]=B@np.linalg.solve(BH@B,BH)
    return P

def node(L,p,w):
    """Return trace, log-weight derivative matrix and numerical rank check."""
    w=np.asarray(w,float);p=np.asarray(p,float)
    if w.shape!=(6,) or np.any(w<=0) or not np.all(np.isfinite(w)):raise ValueError('positive orientation weights required')
    n=np.array(list(product(range(L),repeat=4)));k=(p+2*np.pi*n)/L
    P=fine_projectors(k,w)
    if np.max(abs(np.exp(1j*p)-1))<1e-13:
        U=np.zeros((len(k),6,0),complex)
    else:
        pivot=int(np.argmax(abs(np.exp(1j*p)-1)))
        ix=[a for a,I in enumerate(PLANES) if pivot in I]
        s=np.exp(1j*k[:,:,None]*np.arange(L)).sum(axis=2)
        q=s.prod(axis=1)[:,None]*np.stack([s[:,i]*s[:,j] for i,j in PLANES],axis=1)/L**6
        c=q[:,ix]/np.sqrt(w[ix])[None,:]
        B=P[:,:,ix]*c.conj()[:,None,:]
        BH=B.conj().transpose(0,2,1)
        M=(BH@B).sum(axis=0)
        ev,V=np.linalg.eigh((M+M.conj().T)/2)
        if ev.min()<=0:raise ArithmeticError('coarse curl constraint lost rank')
        U=B@((V/np.sqrt(ev))@V.conj().T)
        assert np.max(abs(np.einsum('nai,naj->ij',U.conj(),U)-np.eye(3)))<1e-8
    Z=U@U.conj().transpose(0,2,1)
    d=np.diagonal(P-Z,axis1=1,axis2=2).real.sum(axis=0)
    A=np.einsum('nai,naj->aij',U.conj(),U)
    squares=(abs(P)**2-2*(P.conj()*Z).real).sum(axis=0)+np.einsum('aij,bji->ab',A,A).real
    J=np.diag(d)-squares
    rank=3*(L**4-1)
    assert abs(d.sum()-rank)<1e-7*max(1,rank)
    assert np.max(abs(J.sum(axis=1)))<1e-7*max(1,rank)
    assert np.max(abs(J-J.T))<1e-8*max(1,rank)
    return d,J

def torus(L,M,w):
    d=np.zeros(6);J=np.zeros((6,6))
    for n in product(range(M),repeat=4):
        a,b=node(L,2*np.pi*np.array(n)/M,w);d+=a;J+=b
    return d/(L*M)**4,J/(L*M)**4

def direct_reference(L,M,w,ca=8.,c1=3.,c2=9.,casimir=False):
    """Finite-torus regular direct p^2 and first orientation-source coefficients.

    w is the six-vector of original source weights; all three Casimirs must
    use the same original Lie metric. A scalar Wilson source uses W'=w;
    an actual Casimir-energy source uses W'=c1*w and its quartic correction.
    This reference is not a full finite-node marked determinant or a
    directed infinite-volume integral.
    """
    w=np.asarray(w,float)
    if w.shape!=(6,) or not np.all(np.isfinite(w)):raise ValueError('six finite orientation weights required')
    if not np.all(np.isfinite([ca,c1,c2])) or ca<=0 or c1<0 or c2<c1*c1-1e-12:raise ValueError('inconsistent Casimir moments')
    d,J=torus(L,M,np.ones(6));pref=(ca-6*c1)/24
    base=pref*d
    mark=pref*(J@w)*(c1 if casimir else 1.)
    if casimir:mark-=.25*(c2-c1*c1)*w*d
    return base,mark


def adjacent_direct_reference(L,M,w,**kw):
    if L<2 or L%2:raise ValueError('adjacent dyadic ratios required')
    a,b=direct_reference(L,M,w,**kw);c,d=direct_reference(L//2,2*M,w,**kw)
    return a-c,b-d


def main():
    count=0
    for L,M,diag,adj in ((2,2,54247/282240,-54247/1128960),(4,1,150947/752640,-150947/3010560)):
        d,J=torus(L,M,np.ones(6));assert np.max(abs(d-(1-L**-4)/2))<1e-12;count+=1
        for i,j in product(range(6),repeat=2):
            truth=diag if i==j else adj if set(PLANES[i])&set(PLANES[j]) else 0.
            assert abs(J[i,j]-truth)<1e-12;count+=1
    # Off-sign anisotropic finite-node marked derivative replay.
    for L in (2,4,8):
        p=np.array([.17,.41,.9,1.3]);w=np.array([1.,1.3,.9,1.1,.8,1.4]);d,J=node(L,p,w)
        h=1e-5
        for j in range(6):
            v=np.zeros(6);v[j]=h
            plus=node(L,p,w*np.exp(v))[0];minus=node(L,p,w*np.exp(-v))[0]
            assert np.max(abs((plus-minus)/(2*h)-J[:,j]))<1e-5;count+=1
        print('L',L,'anisotropic finite-node rank',d.sum(),'orientation derivative eigenvalues',np.linalg.eigvalsh(J)/L**4,flush=True)
    last=None
    for L in (1,2,4,8):
        d,J=torus(L,8//L,np.ones(6));print('fine side 8, L',L,'trace',d[0],'leakage',J[0,[0,1,5]],flush=True)
        if last is not None:
            dd=d-last[0];D=J-last[1];r=45/(16*(L//2)**4)
            assert np.min(dd)>-1e-11 and abs(dd.sum()-r)<1e-10;count+=1
            assert np.linalg.norm(D,2)<=r/2+1e-10;count+=1
        last=d,J
    # Adjacent direct trace and marked normalization on the exact side-four torus.
    w=np.eye(6)[0]
    base,mark=adjacent_direct_reference(4,1,w)
    assert abs(base[0]+(5/12)*(15/512))<1e-12;count+=1
    assert abs(mark[0]+(5/12)*(77/9216))<1e-12;count+=1
    _,markC=adjacent_direct_reference(4,1,w,casimir=True)
    assert np.max(abs(markC-3*mark))<1e-12;count+=1
    _,u=adjacent_direct_reference(4,1,np.ones(6),ca=4,c1=3.5,c2=13.25,casimir=True)
    assert np.max(abs(u+.25*(15/512)))<1e-12;count+=1
    print('side-four adjacent SU2 scalar source mark',mark[0], 'Casimir mark',markC[0], 'reducible uniform Casimir mark',u[0],flush=True)
    print(count,'floating checks PASS (finite original additive geometry)',flush=True)

if __name__=='__main__':main()
