"""Finite checks for BA69: full Wick covariance, spatial averaging and filter.
Exact rational Fourier diagonals on side 4, numerical full Hodge projector.
No continuous Wilson or physical gap test.
"""
from fractions import Fraction as Q
from itertools import product, combinations
import numpy as np


def fourier():
    n=0; pairs=list(combinations(range(4),2)); L=4; V=L**4
    w=[0,2,4,2]; diag={I:[] for I in pairs}
    for k in product(range(L),repeat=4):
        a=[w[i] for i in k]; total=sum(a)
        vals=[Q(a[i]+a[j],total) if total else Q(0) for i,j in pairs]
        assert sum(vals)==(3 if total else 0);n+=1
        for I,v in zip(pairs,vals):assert 0<=v<=1;diag[I].append(v);n+=1
    for I,vals in diag.items():
        assert sum(v*v for v in vals)<=V; n+=1
    # Full complex incidence at actual torus momenta; P=d(d*d)^+ d*.
    for L in (4,6,8):
        K=np.array(list(product(range(L),repeat=4)));z=np.exp(2j*np.pi*K/L)-1;d=np.zeros((len(K),6,4),complex)
        for i,(j,k) in enumerate(pairs):d[:,i,k]=z[:,j];d[:,i,j]=-z[:,k]
        a=(abs(z)**2).sum(axis=1);P=d@d.conj().transpose(0,2,1)/np.where(a>0,a,1)[:,None,None]
        assert np.max(abs(P@P-P))<1e-12;n+=1
        assert np.max(abs(P-P.conj().transpose(0,2,1)))<1e-12;n+=1
        C=np.fft.ifftn(P.reshape(L,L,L,L,6,6),axes=(0,1,2,3));
        assert np.max(abs(C.imag))<1e-12;n+=1
        for i,j in product(range(6),repeat=2):
            assert np.sum(abs(C[...,i,j])**2)<=1+1e-12;n+=1
        for m in (1,2,3):
            # Complete two-orientation energy block, Wick covariance dG/2 |C|².
            pts=list(product(range(m),repeat=3));I=[3,4];cov=0.
            for x,y in product(pts,repeat=2):
                z=(0,*((np.array(y)-x)%L));cov+=sum(1.5*abs(C[z+(i,j)])**2 for i,j in product(I,repeat=2))/(len(pts)*len(I))**2
            assert cov<=1.5/m**3+1e-12;n+=1
    return n


def averaging():
    # Original translation-average algebra on correlated finite periodic states.
    n=0;L=5;states=list(product(range(2),repeat=L))
    for seed in range(1,5):
        # translation invariant correlated rational law
        p=[Q(1+(seed*sum(x)+sum(x[i]*x[(i+1)%L] for i in range(L)))%11) for x in states];p=[v/sum(p) for v in p]
        mean=sum(w*Q(sum(x),L) for x,w in zip(states,p));var=sum(w*(Q(sum(x),L)-mean)**2 for x,w in zip(states,p))
        for m in range(1,L+1):
            B=[[Q(sum(x[(i+j)%L] for j in range(m)),m) for i in range(L)] for x in states]
            for x,b in zip(states,B):assert sum(b)/L==Q(sum(x),L);n+=1
            vb=sum(w*(b[0]-mean)**2 for b,w in zip(B,p));assert var<=vb;n+=1
            # Conditional projection onto an actual sparse subset, same law.
            c={};mass={}
            for x,w in zip(states,p):
                k=x[0];c[k]=c.get(k,Q(0))+w*Q(sum(x),L);mass[k]=mass.get(k,Q(0))+w
            assert sum(mass[k]*(c[k]/mass[k]-mean)**2 for k in c)<=var;n+=1
    # Positive periodic spectral filter: constant cancels, both arcs retained.
    for T in (16,24,32):
        for x in (Q(1,2),Q(4,5),Q(99,100)):
            def C(r):return (x**r+x**(T-r))/(1+x**T)
            for k in (1,2):
                for r in range(k,T//2-3*k+1):
                    D=lambda j:C(j)-2*C(j+k)+C(j+2*k)
                    d=D(r);e=D(r-k)-2*d+D(r+k);q=Q(4,5);f=(1-q)**2*d-q*e
                    assert d>=0 and e>=0;n+=1
                    assert max(f,0)<=(1-q)**2*d;n+=1
                    assert d<=4*k*k/Q(r*r);n+=1
    return n


if __name__=='__main__':
    a=fourier();b=averaging();print('Hodge and actual Wick block controls',a);print('averaging, projection and signed filter controls',b);print('PASS',a+b,'finite algebra/numerical controls; no Wilson-law test')
