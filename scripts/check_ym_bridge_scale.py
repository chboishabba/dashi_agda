#!/usr/bin/env python3
"""Stationary bridge scale algebra and a Q8 one-plaquette Wilson diagnostic."""
from itertools import product
import sympy as S
import numpy as np
Q=S.Rational
count=0

def ck(x):
    global count
    assert x
    count+=1

def exact():
    for p0,f0,l,m in product([(1,2,3),(1,1,1),(2,3,5)],[(1,0,-1),(3,-2,1)], [Q(1,5),Q(2,5),Q(3,5),Q(9,10)],[Q(0),Q(1,10)]):
        p=S.Matrix([Q(x,sum(p0)) for x in p0]); W=S.diag(*p); o=S.ones(3,1); Pi=o*p.T
        ip=lambda x,y:(x.T*W*y)[0]
        f=S.Matrix(f0); f=f-o*ip(o,f); norm=ip(f,f)
        P=m*S.eye(3)+(1-m)*Pi+(l-m)*f*f.T*W/norm
        if min(P)<=0:continue
        z=S.Matrix([v*v/norm-1 for v in f]); I=S.eye(3)
        for a0 in [(0,1,2),(-3,0,2),(1,1,1)]:
            B=S.Matrix(a0)-o*ip(o,S.Matrix(a0)); M=S.diag(*B)
            C=ip(B,z)
            last=None
            for n in (1,2,4,8):
                T=P**n; R=T*T; J=T*M*T
                u=(I+R).inv()*T*B; U=S.diag(*u); L=J-U*R-R*U
                ck(L*o==S.zeros(3,1));ck(L.T*W==W*L)
                ep=2*ip(u,z); conn=ip(f,L*f)/(norm*l**(2*n))
                ck(ep+conn==C)
                ck(ep==ip(B,2*T*(I+R).inv()*z))
                ck(conn==ip(B,(I-2*T*(I+R).inv())*z))
                if last is not None:
                    T0,R0,u0,U0,L0,ep0=last
                    G=T0*(U0*R0+R0*U0)*T0-U*R-R*U
                    ck(G*o==S.zeros(3,1));ck(L==T0*L0*T0+G)
                    ck(ip(f,G*f)/(norm*l**(2*n))==ep0-ep)
                    ck(u==(I+R).inv()*T0*(I+R0)*u0)
                last=T,R,u,U,L,ep
    for x in [Q(i,20) for i in range(21)]:
        F=lambda n:2*x**n/(1+x**(2*n))
        ck(0<=F(2)<=F(1)<=1)
        ck(1-F(1)==(1-x)**2/(1+x*x))
        ck(1-F(8)==(1-F(1))+sum(F(n)-F(2*n) for n in (1,2,4)))

def q8():
    # Q8 elements +1,-1,+i,-i,+j,-j,+k,-k.
    def mul(a,b):
        i,sgn=divmod(a,2); j,t=divmod(b,2)
        sign=sgn^t
        if i==0:return 2*j+sign
        if j==0:return 2*i+sign
        if i==j:return sign^1
        k=6-i-j
        if (i,j) not in ((1,2),(2,3),(3,1)):sign^=1
        return 2*k+sign
    inv=[next(b for b in range(8) if mul(a,b)==0) for a in range(8)]
    a=np.array([1.,-1.,0,0,0,0,0,0]); classes=((0,),(1,),(2,3),(4,5),(6,7))
    W=np.array([len(c)/8 for c in classes]); ac=np.array([a[c[0]] for c in classes]); d=np.sqrt(W)
    def conv(x,y):
        out=np.zeros(8)
        for i,j in product(range(8),repeat=2):out[mul(i,j)]+=x[i]*y[j]
        return out
    for beta in (0.5,1.,2.,3.):
        k=np.exp(beta*a); k/=k.sum(); k4=conv(conv(k,k),conv(k,k))
        C=np.array([[sum(k4[mul(inv[c[0]],b)] for b in cl) for cl in classes] for c in classes]); C=d[:,None]*C/d[None,:]
        for s in (0.,.25,1.,beta):
            E=np.exp(s*ac/2);K=E[:,None]*C*E[None,:]; eig,V=np.linalg.eigh(K); h=V[:,-1]; h*=np.sign(h.sum()); p=h*h; lam=eig/eig[-1]
            P=(K/eig[-1])*h[None,:]/h[:,None]; B=ac-p@ac
            assert np.allclose(P.sum(axis=1),1); assert np.all(lam>0)
            for j in range(4):
                f=V[:,j]/h; z=f*f-1; l=lam[j]; full=np.dot(p*B,z)
                n=2;T=np.linalg.matrix_power(P,n);R=T@T;u=np.linalg.solve(np.eye(5)+R,T@B);J=T@np.diag(B)@T;L=J-np.diag(u)@R-R@np.diag(u)
                ep=2*np.dot(p*u,z); conn=np.dot(p*B,(np.eye(5)-2*T@np.linalg.inv(np.eye(5)+R))@z)
                assert abs(ep+conn-full)<1e-10
                # Check the unscaled residual: dividing its roundoff by tiny l**(2*n) is unstable.
                assert abs(np.dot(p*f,L@f)-l**(2*n)*conn)<1e-10
                if s==beta and j==3: print(f'beta={beta:g} lambda={l:.6f} score={full:+.6f} endpoint={ep:+.6f} connected={conn:+.6f}')
    print('PASS 64 numerical Q8 one-plaquette eigenstate decompositions')

if __name__=='__main__':
    exact();print('PASS',count,'exact rational bridge scale controls');q8()
