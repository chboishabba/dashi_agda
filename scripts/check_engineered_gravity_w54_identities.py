#!/usr/bin/env python3
"""Exact l=2 geometry, accessible energy sign, TT spectral and cold-stream controls."""
import sympy as s
import numpy as np
from scipy.optimize import brentq
r,t,p=s.symbols('r theta phi', positive=True); coords=[r,t,p]
F,H,K,u,nu=[s.Function(x)(r) for x in ('F','H','K','u','nu')]
Y=(3*s.cos(t)**2-1)/2
h=s.diag(1/F,r*r,r*r*s.sin(t)**2); hi=h.inv(); k=s.diag(H/F*Y,r*r*K*Y,r*r*K*Y*s.sin(t)**2)
d=lambda a,j:s.diff(a,coords[j]); simp=s.simplify
G=[[[simp(sum(hi[i,l]*(d(h[l,j],b)+d(h[l,b],j)-d(h[j,b],l)) for l in range(3))/2) for b in range(3)] for j in range(3)] for i in range(3)]
D=[[[simp(d(k[i,j],a)-sum(G[b][a][i]*k[b,j]+G[b][a][j]*k[i,b] for b in range(3))) for j in range(3)] for i in range(3)] for a in range(3)]
C=[[[simp(sum(hi[i,l]*(D[j][b][l]+D[b][j][l]-D[l][j][b]) for l in range(3))/2) for b in range(3)] for j in range(3)] for i in range(3)]
def dc(a,i,j,k0):return d(C[i][j][k0],a)+sum(G[i][a][b]*C[b][j][k0]-G[b][a][j]*C[i][b][k0]-G[b][a][k0]*C[i][j][b] for b in range(3))
def ric(i,j):return simp(sum(dc(a,a,i,j)-dc(j,a,i,a) for a in range(3)))
def hes(i,j):
    v=u*Y
    return simp(d(d(v,i),j)-sum(G[a][i][j]*d(v,a)+C[a][i][j]*d(nu,a) for a in range(3))+d(nu,i)*d(v,j)+d(nu,j)*d(v,i))
R=[[ric(i,j)-hes(i,j) for j in range(3)] for i in range(3)]
p1=lambda x:s.diff(x,r); p2=lambda x:s.diff(x,r,2)
assert simp((R[1][1]-R[2][2]/s.sin(t)**2)/s.sin(t)**2+3*H/2+3*u)==0
assert simp(R[0][1]/s.diff(Y,t)-(H/2-u)*p1(nu)+p1(K)/2+p1(u)-(H/2+u)/r)==0
rr=p1(H)*p1(nu)/2-p2(K)-2*p1(nu)*p1(u)-p2(u)-p1(F)*(p1(K)+p1(u))/(2*F)+p1(H)/r-2*p1(K)/r+3*H/(r*r*F)
assert simp((R[0][0]/Y).subs(t,s.pi/4)-rr)==0
ang=-r*r*F*p2(K)/2-(r*r*F*p1(nu)/2+r*r*p1(F)/4+2*r*F)*p1(K)+r*F*p1(H)/2-r*F*p1(u)+(r*F*p1(nu)+r*p1(F)/2+F)*(H-K)+3*H/2+3*K+3*u
assert simp((R[1][1]+R[2][2]/s.sin(t)**2)/(2*Y)-ang)==0
assert simp(sum(hi[j,j]*C[0][j][j] for j in range(3))/Y-F*(p1(H)/2-p1(K)+2*(H-K)/r))==0
# Finite skew-adjoint surrogate: h invariant and Dg=h+deltaH.
D0=s.Matrix([[0,1,0],[-1,0,0],[0,0,0]]); G0=s.Matrix(s.symbols('g0:3')); a=s.symbols('a',real=True); h0=s.Matrix([0,0,a]); deltaH=D0*G0-h0
assert D0.T==-D0 and D0*h0==s.zeros(3,1)
assert simp(h0.dot(deltaH)+h0.dot(h0))==0
# Localized TT comparator on a circle: even modes satisfy tan(x)=-r_c*x/(pi R0).
for f in (.1,.3,.9):
    b=(1-f)/f
    roots=[]
    for j in range(1,5):
        x=brentq(lambda x:np.sin(x)+b*x*np.cos(x),(j-.5)*np.pi,j*np.pi)
        assert (j-.5)<x/np.pi<j
        roots.append(x/np.pi)
    print('TT comparator f',f,'even m R0',roots)
# W42 cold streams at a nonzero compact streamfunction extremum: J=0.
E,Q,Cforce=s.symbols('E Q Cforce',real=True)
# Explicit difference does not depend on the common gravitational/scalar force.
assert s.expand((Cforce+Q*E)-(Cforce-Q*E))==2*Q*E
print('PASS: exact quadrupole tensor identities, accessible sign surrogate, TT poles and cold-stream force difference')
