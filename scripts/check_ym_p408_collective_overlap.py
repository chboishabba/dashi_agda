"""BA27--29: normalized collective overlap, conditional-colour Jensen, SU2 local curvature.
Finite rational/finite quadrature and one-link Bessel diagnostics, not a mass gap.
"""
from fractions import Fraction as F
from itertools import product
from math import log, sqrt
import numpy as np
from scipy.special import ive, logsumexp


def incidence():
    n=0
    for L in (4,6,8):
        def shift(x,i):return tuple((a+(j==i))%L for j,a in enumerate(x))
        def color(x,i):return 2*i+sum(x[j] for j in range(3) if j!=i)%2
        for x in product(range(L),repeat=3):
            for i,j in ((0,1),(0,2),(1,2)):
                c=[color(x,i),color(shift(x,j),i),color(x,j),color(shift(x,i),j)]
                assert len(set(c))==4;n+=1
    return n


def exact():
    # Positive two-spin shared action. Exact conditional Jensen via integer-weighted AM-GM.
    n=0
    for seed in range(1,17):
        w=[1+(seed*(j+1)+j*j)%9 for j in range(4)];Z=sum(w)
        v=[F(2),F(3,2)];states=list(product(range(2),repeat=2))
        t=[v[0]**(2*x-1)*v[1]**(2*y-1) for x,y in states]
        plus=sum(F(a)*b for a,b in zip(w,t))/Z;minus=sum(F(a)/b for a,b in zip(w,t))/Z
        assert plus*minus>=1;n+=1
        for i in (0,1):
            prodgap=F(1)
            for x in (0,1):
                ids=[j for j,s in enumerate(states) if s[1-i]==x];z=sum(w[j] for j in ids)
                pp=sum(F(w[j])*t[j] for j in ids)/z;mm=sum(F(w[j])/t[j] for j in ids)/z
                prodgap*=(pp*mm)**z
            assert (plus*minus)**Z>=prodgap;n+=1
    return n


def logz(k):
    if k<1e-7:return k*k/8
    return float(log(2*ive(1,k)/k)+k)


def mean(k):return float(ive(2,k)/ive(1,k)) if k else 0.


def local():
    rng=np.random.default_rng(369);n=0;rat=[]
    # Actual SU2 continuous one-link integral via Bessel; numerical, not interval certified.
    for k in np.geomspace(.001,1e5,160):
        b=mean(k);rp=1-3*b/k-b*b
        assert b/k>0 and rp>0;n+=2
        assert (1+k)*b/k>.1 and (1+k)*(1-b)>.1;n+=2
    for beta in (64.,256.,1024.,4096.,16384.):
        R=2.
        for j in range(64):
            # Valid arbitrary endpoint pair with midpoint M=1, d tangent to M.
            r=1-rng.uniform(0,R/(8*beta));v=np.array([0,2*beta*sqrt(1-r*r),0,0])
            tilt=rng.normal(size=3);tilt/=np.linalg.norm(tilt);angle=rng.uniform(0,sqrt(R/(8*beta)))
            B=rng.uniform(2,6)*beta*np.r_[np.cos(angle),np.sin(angle)*tilt];k=np.linalg.norm(B)
            dloc=2*beta*(1-r*mean(k)*B[0]/k)
            if dloc>R:continue
            gap=logz(np.linalg.norm(B+v))+logz(np.linalg.norm(B-v))-2*logz(k)
            for t in (-1.,-.5,0.,.5,1.):
                C=B+t*v;K=np.linalg.norm(C);b=mean(K);vp=np.dot(v,C)/K
                h=b/K*(np.dot(v,v)-vp*vp)+(1-3*b/K-b*b)*vp*vp
                assert h>=.005*np.dot(v,v)/beta;n+=1
            assert gap>=.005*np.dot(v,v)/beta-1e-9;n+=1
            if np.dot(v,v)>0:rat.append(gap*beta/np.dot(v,v))
    return n,min(rat)


def interacting():
    # Actual shared-square quaternion action on finite product nodes. Not Haar-certified.
    from pathlib import Path
    import importlib.util
    p=Path(__file__).with_name('check_ym_p408_full_spatial_bidi.py')
    if not p.exists():p=Path(__file__).with_name('ym_bidi_spatial_score.py')
    spec=importlib.util.spec_from_file_location('wilson',p);w=importlib.util.module_from_spec(spec);spec.loader.exec_module(w)
    w.rng=np.random.default_rng(369);rng=np.random.default_rng(370);N=7
    idx=np.array(list(product(range(3),repeat=N)));nodes=w.rand((N,3));X=nodes[np.arange(N)[None,:],idx]
    A=w.mul(w.mul(w.mul(X[:,0],X[:,1]),w.cj(X[:,2])),w.cj(X[:,3]))[:,0]
    A+=w.mul(w.mul(w.mul(X[:,4],X[:,5]),w.cj(X[:,6])),w.cj(X[:,1]))[:,0]
    colors=((0,4),(1,),(2,5),(3,6));n=0;maxgap=0.
    for beta in (.5,2.3,8.,20.):
        for j in range(8):
            U=w.rand((N,));V=w.rand((N,));S=beta*(A+np.einsum('sij,ij->s',X,U+V));v=beta*(U-V)
            P=np.exp(S-logsumexp(S));L=np.einsum('sij,ij->s',X,v);gap=logsumexp(S+L)+logsumexp(S-L)-2*logsumexp(S)
            assert gap>=-1e-10;n+=1
            total=0.;vv=0.
            for C in colors:
                outside=[i for i in range(N) if i not in C];_,inv=np.unique(idx[:,outside],axis=0,return_inverse=True)
                sums=np.bincount(inv,weights=P);logs=[];var=0.
                for e in C:
                    le=X[:,e]@v[e];loc=0.
                    for g in range(len(sums)):
                        mask=inv==g;sp=S[mask];p=P[mask]/sums[g];x=le[mask]
                        loc+=sums[g]*(logsumexp(sp+x)+logsumexp(sp-x)-2*logsumexp(sp))
                        var+=sums[g]*np.dot(p,(x-np.dot(p,x))**2)
                    logs.append(loc)
                assert gap>=sum(logs)-1e-9;n+=1;total+=sum(logs);vv+=var
                assert np.dot(P,(L-np.dot(P,L))**2)>=var-1e-9;n+=1
            assert gap>=total/len(colors)-1e-9;n+=1
            assert np.dot(P,(L-np.dot(P,L))**2)>=vv/len(colors)-1e-9;n+=1
            maxgap=max(maxgap,gap)
    return n,maxgap


if __name__=='__main__':
    print('PASS geometric colour checks',incidence())
    print('PASS exact rational overlap/Jensen checks',exact())
    n,r=local();print('PASS numerical continuous single-link checks',n,'minimum sampled normalized finite curvature',r)
    n,g=interacting();print('PASS finite interacting two-square checks',n,'max overlap contrast',g)
