#!/usr/bin/env python3
"""Exact actual dyadic curl traces and nested generated-action algebra."""
from itertools import product, combinations
import sympy as S
import numpy as np
from check_ym_bloch_local import Stencil

def dyadic():
    st=Stencil();n=45; pairs=list(combinations(range(4),2));cnt=0
    A=S.Matrix(np.rint(st.A*16).astype(int).tolist())/16
    B=S.Matrix(np.rint(st.B).astype(int).tolist())
    def lift(sh,typ,n,phase,mu=None):
        P=S.zeros(len(typ),n)
        for i,(r,k) in enumerate(zip(sh,typ)):
            P[i,int(k)]=(-1)**int(np.dot(r,phase))*(1 if mu is None else int(r[mu]))
        return P
    sums=[S.Rational(0)]*6
    for phase in product((0,1),repeat=4):
        a=A*lift(st.vs,st.vt,n,phase);g=(a.T*a).inv(method='DM');P=a*g*a.T
        assert P==P.T;cnt+=1
        assert S.trace(P)==45;cnt+=1
        assert P*P==P;cnt+=1
        for c in range(6):sums[c]+=sum(P[6*k+c,6*k+c] for k in range(16))/256
    assert sums==[S.Rational(15,32)]*6;cnt+=6
    phase=(0,)*4;a=A*lift(st.vs,st.vt,n,phase);b=B*lift(st.qs,st.qt,4,phase);assert b==S.zeros(96,4);cnt+=1
    g=(a.T*a).inv(method='DM')
    for mu in range(4):
        bp=B*lift(st.qs,st.qt,4,phase,mu)
        for nu in range(4):
            if nu==mu:continue
            f=bp[:,nu]-a*g*a.T*bp[:,nu]
            expected=S.Matrix([S.Rational((1 if mu<nu else -1),4) if p==tuple(sorted((mu,nu))) else 0 for _ in range(16) for p in pairs])
            assert f==expected;cnt+=96
    print('exact actual dyadic curl checks',cnt,'plane variances',sums,flush=True);return cnt

def nested():
    # Exact stationary quartic and nested determinant/marked inverse identities.
    x,y,q,J,t=S.symbols('x y q J t');cnt=0
    for seed in range(1,9):
        # Analytic family, SPD stationary Hessian, nonconstant Haar factor jets.
        H=S.Matrix([[seed+3,1],[1,seed+2]]);b=S.Matrix([q+J,2*q-J]);v=-H.inv()*b
        S3=(x*x*y+x*q*y+J*x*y)/7;S4=(x**4+y**4+x*x*q*q)/11
        # One-shot elimination cubic and quartic.
        vv={x:v[0],y:v[1]};g=S.Matrix([S.diff(S3,z).subs(vv,simultaneous=True) for z in (x,y)]);v2=-H.inv()*g
        correction=S.expand((g.T*v2)[0]/2)
        # Sequential first x then y: stationary map including cubic correction.
        a=H[0,0];c=H[0,1];d=H[1,1];h=d-c*c/a;x1=-(c*y+b[0])/a
        xcor=-S.diff(S3,x).subs(x,x1)/a;cs3=S3.subs(x,x1);cs4=S4.subs(x,x1)-a*xcor*xcor/2
        sy=-S.diff(cs3,y).subs(y,v[1])/h
        seq4=cs4.subs(y,v[1])-h*sy*sy/2
        assert S.expand(seq4-S4.subs(vv,simultaneous=True)-correction)==0;cnt+=1
        assert S.expand(sy-v2[1])==0;cnt+=1
        assert S.expand(xcor.subs(y,v[1])-c*sy/a-v2[0])==0;cnt+=1
        # Determinant factors and mixed score covariance at arbitrary marked Hessian.
        Ht=H+t*S.Matrix([[1,2],[2,3]])+t*t*S.Matrix([[2,-1],[-1,1]])
        pivot=Ht[0,0];schur=Ht[1,1]-Ht[1,0]*Ht[0,1]/pivot
        assert S.cancel(Ht.det()-pivot*schur)==0;cnt+=1
        lg=lambda M:(S.trace(M.subs(t,0).inv()*M.diff(t,2).subs(t,0))/2-S.trace((M.subs(t,0).inv()*M.diff(t).subs(t,0))**2)/2)
        assert S.cancel(lg(Ht)-lg(S.Matrix([[pivot]]))-lg(S.Matrix([[schur]])))==0;cnt+=1
        g1=S.Matrix([seed,2]);g2=S.Matrix([1,seed+1]);r1=g1[1]-c*g1[0]/a;r2=g2[1]-c*g2[0]/a
        assert (g1.T*H.inv()*g2)[0]==g1[0]*g2[0]/a+r1*r2/h;cnt+=1
    print('nested exact checks',cnt,flush=True);return cnt
if __name__=='__main__':print('PASS',dyadic()+nested(),'exact checks; no uniform interacting norm claim')
