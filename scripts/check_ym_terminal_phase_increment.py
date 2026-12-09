#!/usr/bin/env python3
"""Exact finite spectral and gapless inverse-square controls; not Wilson integration."""
from fractions import Fraction as Q
from itertools import product
import json
import sympy as S


def run():
    checks=0
    q=Q(1,2)
    for a,b,c in product(range(1,5),repeat=3):
        # A mixture may contain an arbitrary stationary plateau.
        x=[Q(1,4),Q(3,4),Q(1)]
        w=[Q(a,11),Q(b,13),Q(c,7)]
        m=[sum(v*z**n for v,z in zip(w,x)) for n in range(13)]
        d=[m[n]-m[n+1] for n in range(12)]
        for n in range(12):
            assert d[n]==sum(v*(1-z)*z**n for v,z in zip(w,x)); checks+=1
            assert d[n]==sum(v*(1-z)*z**n for v,z in zip(w[:2],x[:2])); checks+=1
        # Exact support isolation with degree-one interpolation on the two nonzero-weight atoms.
        H=S.Matrix(2,2,lambda i,j:S.Rational(q*d[i+j]-d[i+j+1]))
        for j in range(2):
            other=x[1-j];v=S.Matrix([-S.Rational(other),1])/(S.Rational(x[j]-other))
            assert (v.T*H*v)[0]==S.Rational(w[j]*(1-x[j])*(q-x[j]));checks+=1
        assert d[11]>q*d[10]; checks+=1
        # If all positive-energy support lies <= q, adjacent decrement ratio obeys q.
        xs=[Q(1,4),Q(1,2),Q(1)]
        for n in range(8):
            u=sum(v*(1-z)*z**n for v,z in zip(w,xs));v=sum(vv*(1-z)*z**(n+1) for vv,z in zip(w,xs));assert v<=q*u;checks+=1
    # Gapless continuum spectral law 2E exp(-E) dE, positive for every E>0.
    E,t,h=S.symbols('E t h', positive=True)
    assert S.integrate(2*E*S.exp(-E), (E,0,S.oo))==2;checks+=1
    C=S.integrate(2*E*S.exp(-(1+t)*E),(E,0,S.oo))
    assert S.simplify(C-2/(1+t)**2)==0;checks+=1
    assert S.simplify(C-C.subs(t,t+h)-2*h*(2+2*t+h)/((1+t)**2*(1+t+h)**2))==0;checks+=1
    assert S.limit(t**3*(C-C.subs(t,t+h)),t,S.oo)==4*h;checks+=1
    assert S.limit((C-C.subs(t,t+1)).subs(t,t+1)/(C-C.subs(t,t+1)),t,S.oo)==1;checks+=1
    return {'status':'PASS','assertions':checks,'finite_mixtures':64,'scope':'Exact spectral plateau cancellation, support controls, and explicit gapless inverse-square spectral comparator; not a Wilson measure or physical gap proof.'}

if __name__=='__main__':print(json.dumps(run(),sort_keys=True))
