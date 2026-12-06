"""Numerical comparator for the full 4D Gaussian alias formula.
Independent twisted real-space constrained curl solve, no nonlinear claim.
"""
import numpy as np
from itertools import product, combinations

D=4

def transverse(p):
    d=np.expm1(1j*np.array(p))
    return np.linalg.svd(d.conj()[None,:],full_matrices=True)[2].conj().T[:,1:]

def alias(L,p):
    p=np.array(p);U=transverse(p)
    # Each coordinate uses L aliases in [-pi,pi).
    ns=[range(int(np.ceil((-np.pi*L-x)/(2*np.pi))),int(np.ceil((-np.pi*L-x)/(2*np.pi)))+L) for x in p]
    P=p+2*np.pi*np.array(list(product(*ns))); k=P/L
    h=np.sinc(P/(2*np.pi))/np.sinc(k/(2*np.pi))
    lam=4*np.sum(np.sin(k/2)**2,axis=1)
    c=np.sum(np.prod(h*h,axis=1)[:,None]*h*h/lam[:,None],axis=0)/L**2
    C=U.conj().T@np.diag(c)@U
    return np.linalg.inv(C),C

def direct(L,p):
    U=transverse(p);sites=list(product(range(L),repeat=D));ids={x:i for i,x in enumerate(sites)}
    n=len(sites);d=np.zeros((6*n,4*n),complex);Q=np.zeros((4,4*n),complex)
    def move(x,i,t=1):
        y=list(x);y[i]+=t;phase=np.exp(1j*p[i]*(y[i]//L));y[i]%=L
        return tuple(y),phase
    for a,x in enumerate(sites):
        for f,(i,j) in enumerate(combinations(range(D),2)):
            xi,pi=move(x,i);xj,pj=move(x,j)
            d[6*a+f,4*a+i]+=1;d[6*a+f,4*ids[xi]+j]+=pi
            d[6*a+f,4*ids[xj]+i]-=pj;d[6*a+f,4*a+j]-=1
        for i in range(D):
            for t in range(L):
                y,z=move(x,i,t);Q[i,4*ids[y]+i]+=z/n
    T=U.conj().T@Q;H=d.conj().T@d
    KKT=np.block([[H,T.conj().T],[T,np.zeros((3,3))]])
    rhs=np.vstack([np.zeros((4*n,3)),np.eye(3)])
    sol=np.linalg.lstsq(KKT,rhs,rcond=1e-12)[0]
    assert np.linalg.norm(KKT@sol-rhs)<1e-8
    return -sol[-3:]

def main():
    cases=[(.3,.7,1.2,-.4),(1.3,-2.4,.9,2.8),(np.pi,0,0,0),(.1,.03,-.2,.25),(2.1,0,1.7,0)]
    worst=0.;drift=0.;checks=0
    for p in cases:
        for L in (1,2,3):
            K,C=alias(L,p);R=direct(L,p);err=np.linalg.norm(K-R,ord=2)
            assert err<1e-8;worst=max(worst,err);checks+=1
        for L in (2,4,8,16):
            K,C=alias(L,p);K2,C2=alias(2*L,p)
            err=np.linalg.norm(C-C2,ord=2)*L**2;drift=max(drift,err)
            assert err<=157;checks+=1
            w=np.sum(abs(np.expm1(1j*np.array(p)))**2)
            eig=np.linalg.eigvalsh(K)
            assert eig.min()>=w-1e-10 and eig.max()<=(np.pi/2)**12*w+1e-10;checks+=1
    print('NUMERICAL',checks,'PASS; max KKT/alias discrepancy',worst)
    print('max L^2 adjacent covariance drift on tested modes',drift)
    print('Analytic uniform bound belongs to proof note; samples are not that proof.')
if __name__=='__main__': main()
