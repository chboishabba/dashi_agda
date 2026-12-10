"""Exact spectral moment pulling and original Wilson paired-loop force diagnostic.
Finite checks only; no physical gap, calibrated continuum mark or mixing claim.
"""
from fractions import Fraction as F
from math import comb, sqrt, log
from pathlib import Path
import importlib.util
import numpy as np


def chebs(x,d):
    v=[F(1)]
    if d:v.append(x)
    for j in range(1,d):v.append(2*x*v[-1]-v[-2])
    return v


def approx(n,d,x):
    ts=chebs(x,min(d,n));p=F(0);tail=F(0)
    for j in range(n+1):
        k=abs(n-2*j);w=F(comb(n,j),2**n)
        if k<=d:p+=w*ts[k]
        else:tail+=w
    return p,tail


def exact():
    count=0
    for n in range(41):
        for d in range(n+1):
            for x in (F(0),F(1,7),F(1,2),F(5,7),F(1)):
                p,t=approx(n,d,x);assert abs(x**n-p)<=t;count+=1
                if d==n:assert p==x**n;count+=1
    for L in range(8,25):
        for k in (1,2):
            for n in range(k,L-k+1):
                q=F(4,5);d=5
                for x in (F(1,7),F(1,2),F(6,7),F(1)):
                    coeff=[(1+q*q,n),(1+q*q,L-n),(-q,n-k),(-q,n+k),(-q,L-n-k),(-q,L-n+k)]
                    direct=sum(c*x**j for c,j in coeff);z=F(0);e=F(0)
                    for c,j in coeff:
                        v,t=approx(j,d,x);z+=c*v;e+=abs(c)*t
                    assert abs(direct-z)<=e;count+=1
    for xs in ((F(1,5),F(1,2),F(4,5)),(F(0),F(1,4),F(1)),(F(3,4),)*3):
        w=(F(1,6),F(2,6),F(3,6));mean=lambda a:sum(p*x for p,x in zip(w,a))
        for n in (1,2,4,8,16):
            v=[x**n for x in xs];m=mean(v);var=mean([(x-m)**2 for x in v]);assert mean([x*x for x in v])==m*m+var;count+=1
            # Pull coarse means back on the partition {0,1}|{2}.
            z=(w[0]*v[0]+w[1]*v[1])/(w[0]+w[1]);pull=[z,z,v[2]]
            assert mean([(x-y)*y for x,y in zip(v,pull)])==0;count+=1
            assert mean([x*x for x in v])==mean([x*x for x in pull])+mean([(x-y)**2 for x,y in zip(v,pull)]);count+=1
    # Exact denominator-cleared two-replica determinant, signed raw marks.
    for i in range(1,21):
        a=[(F(i-3),F(2),F(-3)),(F(4),F(1-i),F(i)),(F(-2),F(3),F(1))];w=(F(1,6),F(2,6),F(3,6));
        D=sum(p*z[0] for p,z in zip(w,a));E=sum(p*z[1] for p,z in zip(w,a));R=sum(p*z[2] for p,z in zip(w,a))
        det=D*sum(p*(z[1]-E)*(z[2]-R) for p,z in zip(w,a))-E*sum(p*(z[0]-D)*(z[2]-R) for p,z in zip(w,a))
        assert det==sum(p*t*(x[0]*y[1]-x[1]*y[0])*(y[2]-x[2])/2 for p,x in zip(w,a) for t,y in zip(w,a));count+=1
    print('PASS exact rational checks',count,flush=True)


def actual():
    p=Path(__file__).with_name('check_ym_p408_full_spatial_bidi.py')
    if not p.exists():p=Path(__file__).with_name('ym_bidi_spatial_score.py')
    spec=importlib.util.spec_from_file_location('wilson',p);w=importlib.util.module_from_spec(spec);spec.loader.exec_module(w)
    w.L=(4,4,4,16);w.coords=np.indices(w.L);w.parity=[sum(w.coords[j] for j in range(4) if j!=i)%2 for i in range(4)];w.beta=2.3
    w.r=4;w.k=2;w.q=.8
    count=0
    for s in (0.,1.15,2.3):
        data=[]
        for chain in range(3):
            w.rng=np.random.default_rng(369+chain);U=w.rand((4,)+w.L)
            for _ in range(24):w.update(U,s)
            for _ in range(32):
                w.update(U,s);a,d,e,q=w.obs(U);comp=np.zeros(4);direct=0.
                for i in range(4):
                    sign=1 if i<3 else -1;u=U[i];vs=[];bs=[];types=[]
                    for j in range(4):
                        if i==j:continue
                        mixed=3 in (i,j);c=w.beta if mixed else s
                        f=w.mul(w.mul(U[j],w.sh(U[i],j)),w.cj(w.sh(U[j],i)))
                        b=w.mul(w.mul(w.cj(w.sh(U[j],j,-1)),w.sh(U[i],j,-1)),w.sh(w.sh(U[j],j,-1),i))
                        for v in (f,b):vs.append(v);bs.append(c);types.append(int(mixed))
                    staple=sum(c*v for c,v in zip(bs,vs));x=(u*staple).sum(axis=-1)
                    direct+=sign*((staple*staple).sum(axis=-1)-x*x).sum()
                    H=[w.mul(u,w.cj(v)) for v in vs]
                    for j in range(6):
                        h=H[j];c=bs[j];comp[0]+=sign*c*c*(1-h[...,0]**2).sum()
                        for k in range(j):
                            g=H[k];raw=(vs[j]*vs[k]).sum(axis=-1)-h[...,0]*g[...,0]
                            minus=w.mul(h,w.cj(g))[...,0];plus=w.mul(h,g)[...,0];pair=(minus-plus)/2
                            assert np.max(abs(raw-pair))<2e-12;count+=1
                            comp[1+types[j]+types[k]]+=sign*2*c*bs[k]*pair.sum()
                assert abs(comp.sum()-direct)<1e-7;count+=1
                expected=4*s*s*sum((1-w.plaq(U,i,j)**2).sum() for i in range(3) for j in range(i+1,3))
                assert abs(comp[0]-expected)<1e-7;count+=1
                data.append([d,e,*comp])
        z=np.array(data);D,E=z[:,:2].mean(axis=0);J=D*z[:,1]-E*z[:,0];contrib=(J[:,None]*z[:,2:]).mean(axis=0)
        print('s',s,'observations',len(z),'D E',D,E,'det components',contrib.tolist(),'total',contrib.sum(),flush=True)
        # Block diagnostic, not a confidence interval. Recompute D,E in each chain.
        local=[]
        for zz in z.reshape(3,32,6):
            d,e=zz[:,:2].mean(axis=0);local.append(float(((d*zz[:,1]-e*zz[:,0])*zz[:,2:].sum(axis=1)).mean()))
        print('chain determinants',local,flush=True)
    print('PASS original Wilson numerical identities',count,flush=True)


if __name__=='__main__':exact();actual()
