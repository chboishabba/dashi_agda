#!/usr/bin/env python3
"""DASHI EP1 enclosure controls: exact rational checks and numerical diagnostics.
EP arXiv:2003.01925v4; no Lean or primality proof receipt.
"""
from fractions import Fraction as F
from math import gcd, isqrt
import mpmath as mp

SCALE=2**64
PI=F(3141592653589793,10**15)


def odd(n,z):
    s=2*sum((z**(2*j+1)/F(2*j+1) for j in range(n)),F(0))
    return s,s+2*z**(2*n+1)/((2*n+1)*(1-z*z))


def logcap(x):
    x=F(x)
    assert x>=1
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**k: k-=1
    y=x/2**k
    assert 1<=y<2
    l,u=odd(32,(y-1)/(y+1)); l2,u2=odd(32,F(1,3))
    lo=(k*l2+l)*SCALE; hi=(k*u2+u)*SCALE
    return F(lo.numerator//lo.denominator,SCALE),F(-((-hi.numerator)//hi.denominator),SCALE)


def root(x,p):
    t=x*SCALE**p
    n=isqrt(t)
    if p==4: n=isqrt(n)
    if n**p<t: n+=1
    assert (n-1)**p<t<=n**p
    return F(n,SCALE)


def ep(Q,l,L,V,X,Y,phi,pi):
    return ((1/(8*phi)+F(1,6))/pi)*X*L+(F('.184')*Q+F('8.396'))*X+(F('6.05')*Q+F('158.745'))*X/l+(F('5.048')*Q**2+F('152.085')*Q+F('1731.270'))*X/l**2+(F('.184')*Q+F('8.250'))*Y*V+(F('5.254')*Q**2+F('121.765')*Q+F('939.260'))*Y+(F('80.768')*Q**2+F('1753.168')*Q+F('11605.056'))*X/l**3-F('237.934')


def m(x):
    return mp.mpf(x.numerator)/x.denominator if isinstance(x,F) else mp.mpf(x)


def ep_numeric(q,x,phi):
    Q,L=mp.log(q),mp.log(x); X=mp.sqrt(x);Y=mp.sqrt(X)
    return (1/(8*mp.pi*phi)+1/(6*mp.pi))*X*L+(mp.mpf('.184')*Q+mp.mpf('8.396'))*X+(mp.mpf('6.05')*Q+mp.mpf('158.745'))*X/L+(mp.mpf('5.048')*Q**2+mp.mpf('152.085')*Q+mp.mpf('1731.270'))*X/L**2+(mp.mpf('.184')*Q+mp.mpf('8.250'))*Y*mp.log(L)+(mp.mpf('5.254')*Q**2+mp.mpf('121.765')*Q+mp.mpf('939.260'))*Y+(mp.mpf('80.768')*Q**2+mp.mpf('1753.168')*Q+mp.mpf('11605.056'))*X/L**3-mp.mpf('237.934')


def upper(q,x,phiL):
    _,Q=logcap(q);l,L=logcap(x);_,V=logcap(L)
    assert l>1
    return ep(Q,l,L,V,root(x,2),root(x,4),F(phiL),PI)


def main():
    mp.mp.dps=100
    nlog=nroot=nref=nphi=nend=nrect=0
    for d in (3,9,27,81):
        for j in range(d//3+1):
            z=F(j,d)
            a,b=odd(32,z);c,e=odd(64,z)
            assert 0<=a<=c<=e<=b
            nref+=1
    for x in (F(1),F(3,2),F(2),F(3),F(7),F(4097),F(10**12),F(2**4095+123)):
        l,L=logcap(x)
        assert m(l)<=mp.log(m(x))<=m(L)
        nlog+=1
        if x.denominator==1:
            for p in (2,4): root(x.numerator,p);nroot+=1
    assert m(PI)<mp.pi
    for q in (3,4,7,49,121,4096,4097):
        phi=sum(gcd(a,q)==1 for a in range(q));assert 2<=phi<=q;nphi+=1
        pl,pu=(phi,phi) if q<=4096 else (2,q)
        for x in (q,10*q,10**8*q):
            assert m(upper(q,x,pl))>=ep_numeric(q,x,phi);nend+=1
        for width in (1,17,10000,10**8):
            lo=q;hi=lo+width
            for pieces in (1,4,8,32):
                points=[lo+width*j//pieces for j in range(pieces+1)]
                assert points[0]==lo and points[-1]==hi
                lower=sum((F(b-a,pu)/logcap(b)[1] for a,b in zip(points,points[1:])),F(0))
                assert 0<=lower and m(lower)<=(mp.li(hi)-mp.li(lo))/phi
                margin=lower-upper(q,lo,pl)-upper(q,hi,pl)
                k=max(0,margin.numerator//margin.denominator+1)
                if k>0: assert k-1<=margin<k
                nrect+=1
    print(f'PASS odd_refinement={nref} log={nlog} roots={nroot} totient={nphi} endpoint={nend} rectangles={nrect}')


if __name__=='__main__': main()
