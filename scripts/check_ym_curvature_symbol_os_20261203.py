"""Averaged Gaussian curvature factorization and reflection support controls.
Numerical alias comparisons; exact finite OS controls; no interacting gap claim.
"""
from fractions import Fraction as F
from itertools import product, combinations
import numpy as np

AXES=tuple(combinations(range(4),2))

def coefficients(L,p):
    p=np.asarray(p,dtype=complex)
    # One representative per alias; analytic continuation uses the same list.
    starts=[min(0,max(1-L,int(np.ceil((-np.pi*L-x.real)/(2*np.pi))))) for x in p]
    ns=[range(s,s+L) for s in starts]
    n=np.array(list(product(*ns))); P=p+2*np.pi*n; k=P/L
    h=(np.sinc(P/(2*np.pi))/np.sinc(k/(2*np.pi)))**2
    lam=L**2*np.sum(4*np.sin(k/2)**2,axis=1)
    a=np.prod(h,axis=1)[:,None]*h
    iz=np.flatnonzero(np.all(n==0,axis=1))[0]; mask=np.arange(len(n))!=iz
    R=np.sum(a[mask]/lam[mask,None],axis=0)
    return a[iz],lam[iz],R,np.prod(h[iz])

def regular(L,p):
    a,lam,R,h=coefficients(L,p);p=np.asarray(p,dtype=complex)
    d=np.exp(1j*p)-1;ds=np.exp(-1j*p)-1
    T=1/(a+lam*R)
    f=1/h-np.sum(ds*d*R*T/a)
    W=np.array([T[i]*T[j]/f for i,j in AXES])
    B=np.zeros((6,4),complex);Bs=np.zeros((4,6),complex)
    for r,(i,j) in enumerate(AXES):
        B[r,j]=d[i]; B[r,i]=-d[j]; Bs[j,r]=ds[i];Bs[i,r]=-ds[j]
    K=Bs@np.diag(W)@B
    K2=lam*np.diag(T)-np.outer(T*d,T*ds)/f
    return K,K2,W

def quotient(L,p):
    a,lam,R,_=coefficients(L,p);p=np.asarray(p,dtype=complex)
    d=np.exp(1j*p)-1; ds=np.exp(-1j*p)-1
    inv=1/(a/lam+R)
    return np.diag(inv)-np.outer(inv*d,inv*ds)/np.sum(ds*d*inv)

def gaussian_checks():
    worst=0.;count=0; minweight=1e9;maxweight=0.
    points=[(.3,.7,1.2,-.4),(1.3,-2.4,.9,2.8),(np.pi,0,0,0),(.1,.03,-.2,.25),(2.1,0,1.7,0), (1e-5,-2e-5,3e-5,4e-5)]
    for L in (1,2,4,8):
        for p in points:
            K,K2,W=regular(L,p);Q=quotient(L,p)
            err=max(np.max(abs(K-K2)),np.max(abs(K-Q)))
            assert err<2e-11,(L,p,err);worst=max(worst,err);count+=2
            assert np.max(abs(K@(np.exp(1j*np.array(p))-1)))<2e-11;count+=1
            assert np.max(abs(W.imag))<1e-12 and np.min(W.real)>0;count+=1
            minweight=min(minweight,np.min(W.real));maxweight=max(maxweight,np.max(W.real))
            z=np.array(p)+1j*np.array([.001,-.002,.001,.0005]);K,K2,W=regular(L,z);Q=quotient(L,z)
            err=max(np.max(abs(K-K2)),np.max(abs(K-Q)))
            assert err<2e-11,(L,z,err);worst=max(worst,err);count+=2
        # Analytic zero-momentum value (no gauge projection division).
        K,K2,W=regular(L,np.zeros(4));assert np.max(abs(K))==0 and np.max(abs(K2))==0;count+=1
        assert np.max(abs(W-1))<1e-14;count+=1
    print('NUMERICAL',count,'PASS, max regular/quotient discrepancy',worst,'sample weight range',minweight,maxweight)

def exact_os():
    count=0
    for r in (F(1,4),F(1,2),F(3,4),F(9,10)):
        def gram(a,b): return sum(x*y*r**abs(s+t) for s,x in a.items() for t,y in b.items())
        # One-sided marks preserve the original same-time reflected form.
        tests=[{0:F(1)},{1:F(1)},{0:F(1,3),2:F(2,3)},{1:F(-2),3:F(3)}]
        for a,b in product(tests,repeat=2):
            assert gram(a,b)==sum(x*r**s for s,x in a.items())*sum(y*r**t for t,y in b.items());count+=1
        for c in product((-1,0,1),repeat=len(tests)):
            val=sum(c[i]*c[j]*gram(a,b) for i,a in enumerate(tests) for j,b in enumerate(tests))
            assert val>=0;count+=1
        # Equivariant but support-violating mark, positive density is insufficient.
        bad={-1:F(1),1:F(-1)}
        assert gram(bad,bad)==2*r*r-2<0;count+=1
        # Spatial filter / transfer on a direct sum: same H, no invented eigenvalue.
        for n in range(1,9):
            weights=(F(2,3),F(1,3));eigen=(r,F(1,2))
            f=(F(1,4),F(3,5)); t=sum(w*h*h*e**n for w,h,e in zip(weights,f,eigen))
            assert t<=max(eigen)**n*sum(w*h*h for w,h in zip(weights,f));count+=1
    print('EXACT OS support/transfer controls',count,'PASS')

if __name__=='__main__':
    gaussian_checks();exact_os()
