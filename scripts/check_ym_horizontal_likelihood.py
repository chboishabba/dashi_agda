"""Finite exact likelihood/cumulant identities and compact numerical comparator.
Not an evaluation of the original Wilson law or proof kernel.
"""
from fractions import Fraction as F
from itertools import product
import numpy as np


def exact():
    n = 0
    # Two normalized finite fibre laws, all strictly positive.
    for a,b,c,d in product(range(1,6), repeat=4):
        p = [F(a,a+b), F(b,a+b)]
        q = [F(c,c+d), F(d,c+d)]
        r = [y/x for x,y in zip(p,q)]
        chi = sum(x*(z-1)**2 for x,z in zip(p,r))
        assert sum(x*z for x,z in zip(p,r)) == 1; n += 1
        for f,g in product(range(-2,3),repeat=2):
            v = [F(f), F(g)]
            m = sum(x*y for x,y in zip(p,v))
            var = sum(x*(y-m)**2 for x,y in zip(p,v))
            shift = sum((y-x)*z for x,y,z in zip(p,q,v))
            assert shift**2 <= chi*var; n += 1
            # Exact covariance drift with base-centered observables.
            w = [F(g+1), F(f-2)]
            mw = sum(x*y for x,y in zip(p,w))
            u = [x-m for x in v]; z = [x-mw for x in w]
            cv = sum(x*y*t for x,y,t in zip(p,u,z))
            cvq = sum(x*y*t for x,y,t in zip(q,u,z))-sum(x*y for x,y in zip(q,u))*sum(x*y for x,y in zip(q,z))
            assert cvq-cv == sum(x*(rr-1)*y*t for x,rr,y,t in zip(p,r,u,z))-sum(x*(rr-1)*y for x,rr,y in zip(p,r,u))*sum(x*(rr-1)*t for x,rr,t in zip(p,r,z)); n += 1
    # Row-sum bound on arbitrary signed collective cumulants, repeated labels.
    for v in product(range(-2,3), repeat=3):
        norm2 = sum(x*x for x in v)
        # symmetric four-tensor supported on equal and neighboring roots
        ts = [(i,j,k,l, F(1,1+max(i,j,k,l)-min(i,j,k,l))) for i,j,k,l in product(range(3),repeat=4)]
        C = max(sum(t[4] for t in ts if t[0]==i) for i in range(3))
        total = sum(w*v[i]*v[j]*v[k]*v[l] for i,j,k,l,w in ts)
        assert abs(total) <= C*norm2**2; n+=1
    return n


def numerical():
    # Compact periodic reference with compensated movement w=v+q.
    # Exact factor cancellation at epsilon=0. Trapezoid comparator only.
    N=192; q=np.arange(N)[:,None]*2*np.pi/N; w=np.arange(N)[None,:]*2*np.pi/N
    n=0
    for eps,k,lam in product([0.,.01,.1,.4],[0.,1.],[.5,3.]):
        def density(q0): return np.exp(k*np.cos(q0)+lam*np.cos(w)+eps*np.cos(q0)*np.sin(w))
        raw=density(q); mu=raw/raw.sum(); marginal=mu.sum(axis=1); p=mu/marginal[:,None]
        for t in [-1.,-.5,.1,.5,1.]:
            R=density(q+t)/raw; Z=(p*R).sum(axis=1,keepdims=True); r=R/Z
            assert np.max(abs((p*r).sum(axis=1)-1))<1e-13; n+=1
            chi=(p*(r-1)**2).sum(axis=1)
            # Pointwise weighted variance receiver, nonconstant signed mark.
            f=np.sin(w)+.3*np.cos(2*w); m=(p*f).sum(axis=1,keepdims=True)
            delta=(p*(r-1)*(f-m)).sum(axis=1); var=(p*(f-m)**2).sum(axis=1)
            assert np.max(delta**2-chi*var)<1e-13; n+=1
            # Exact log derivative of conditional likelihood.
            st=eps*np.sin(q+t)*np.sin(w); pt=p*r; centered=st-(pt*st).sum(axis=1,keepdims=True)
            dt=1e-5
            def ratio(tau):
                rr=density(q+tau)/raw; return rr/(p*rr).sum(axis=1,keepdims=True)
            derivative=(ratio(t+dt)-ratio(t-dt))/(2*dt)
            assert np.max(abs(derivative+r*centered))<1e-8; n+=1
            if eps==0:
                assert np.max(chi)<1e-27; n+=1
            # Noncompensated movement has a nonzero response even when eps=0.
            if eps==0:
                pu=np.exp(lam*np.cos(w+t)); pu/=pu.sum(axis=1,keepdims=True)
                assert np.dot(marginal,((pu-p)**2/p).sum(axis=1))>1e-7; n+=1
    return n

if __name__=='__main__':
    print(f'{exact()} exact rational checks; {numerical()} numerical compact comparator checks PASS')
