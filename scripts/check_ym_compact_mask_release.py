#!/usr/bin/env python3
"""Finite exact mask-release, log-jet and conditional-cumulant identities.
Not continuous Wilson integration or a test of the analytic halo estimates.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
from random import Random

rng = Random(369)
checks = 0
def ck(ok):
    global checks
    assert ok
    checks += 1

def norm(w):
    z = sum(w)
    assert z > 0
    return [a/z for a in w]

def E(w, f):
    return sum(a*b for a,b in zip(w,f))

def cov(w, f, g):
    return E(w,[a*b for a,b in zip(f,g)])-E(w,f)*E(w,g)

def kap3(w,f,g,h):
    m,n,l=E(w,f),E(w,g),E(w,h)
    return E(w,[(a-m)*(b-n)*(c-l) for a,b,c in zip(f,g,h)])

for n in (3,4,5):
    xs=list(product((0,1),repeat=n))
    for trial in range(3):
        # Positive nonproduct rare-defect weights, finite comparator only.
        w=[F(rng.randrange(1,5), 64**sum(x)) for x in xs]
        B=[[F(x[i]) for x in xs] for i in range(n)]
        f=[F(rng.randrange(-3,4)) for x in xs]
        g=[F(rng.randrange(-3,4)) for x in xs]
        h=[F(rng.randrange(-3,4)) for x in xs]
        def raw(mask):
            return [a*prod(t if x[i] else 1 for i,t in enumerate(mask)) for a,x in zip(w,xs)]
        masks=list(product((F(0),F(1,3),F(1)),repeat=n))
        if n==5: masks=rng.sample(masks,30)+[(F(0),)*n,(F(1),)*n]
        for mask in masks:
            for i in range(n):
                m=list(mask); m[i]=F(1); W=raw(m); nu=norm(W)
                m[i]=F(0); W0=raw(m); nu0=norm(W0)
                p=E(nu,B[i]); s=1-p
                ck(sum(W0)==s*sum(W))
                ck(p<=F(1,16))  # comparator's local odds; not a Wilson bound
                # Derivatives of log Z1-log Z0 for an exponent with
                # labelled first scores f,g and mixed direct score h.
                p_f=cov(nu,B[i],f); p_g=cov(nu,B[i],g)
                p_fg=kap3(nu,B[i],f,g)+cov(nu,B[i],h)
                ck(E(nu,f)-E(nu0,f)==p_f/s)
                ck(E(nu,h)+cov(nu,f,g)-E(nu0,h)-cov(nu0,f,g)
                   ==p_fg/s+p_f*p_g/s**2)
                for j in range(n):
                    if i==j: continue
                    mj=list(mask); mj[i]=mj[j]=F(1); nuj=norm(raw(mj))
                    mj[j]=F(0); nuj0=norm(raw(mj))
                    pj=E(nuj,B[j]); pi=E(nuj,B[i])
                    ck(pi-E(nuj0,B[i])==cov(nuj,B[i],B[j])/(1-pj))
        # Telescoping complete release with arbitrary fixed order.
        order=list(range(n));rng.shuffle(order)
        m=[F(0)]*n; ratio=F(1); delta_f=F(0);delta_fg=F(0)
        for i in order:
            W0=raw(m);nu0=norm(W0);m[i]=F(1);W=raw(m);nu=norm(W)
            p=E(nu,B[i]);ratio/=1-p
            delta_f+=cov(nu,B[i],f)/(1-p)
            delta_fg+=(kap3(nu,B[i],f,g)+cov(nu,B[i],h))/(1-p)+cov(nu,B[i],f)*cov(nu,B[i],g)/(1-p)**2
            ck(sum(W)/sum(W0)==1/(1-p))
        z0=raw([F(0)]*n);z1=raw([F(1)]*n);v0=norm(z0);v1=norm(z1)
        ck(ratio==sum(z1)/sum(z0))
        ck(delta_f==E(v1,f)-E(v0,f))
        ck(delta_fg==E(v1,h)+cov(v1,f,g)-E(v0,h)-cov(v0,f,g))
print(f'{checks} exact assertions PASS')
