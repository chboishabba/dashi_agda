#!/usr/bin/env python3
"""Finite exact controls for moving-vacuum endpoint geometry; not Wilson sampling."""
import sympy as s
from random import Random
rng=Random(408)
checks=0
def ck(x):
    global checks
    assert x
    checks+=1
for _ in range(24):
    n=3; I=s.eye(n); one=s.ones(n,1); pi=s.Matrix([s.Rational(i,6) for i in (1,2,3)]); P=s.diag(*pi)
    W=P.copy()
    for i,j in ((0,1),(0,2),(1,2)):
        a=s.Rational(rng.randrange(1,5),60);W[i,j]=W[j,i]=a;W[i,i]-=a;W[j,j]-=a
    Q=(P.inv()*W)**2;L=I-Q;W=P*Q;Pi=one*pi.T
    u=s.Matrix([rng.randrange(-4,5) for j in range(n)]);u=u-one*(pi.T*u)[0]
    w=(L+Pi).inv()*u;v=(I+Q)*w
    ck(L*w==u);ck(L*v==(I+Q)*u);ck((pi.T*v)[0]==0)
    R=s.Matrix(n,n,lambda i,j:rng.randrange(-4,5));R=R+R.T
    g=s.Matrix([sum(Q[i,j]*R[i,j] for j in range(n)) for i in range(n)])
    x=(I+Q).inv()*g;r=R-x*one.T-one*x.T;J=Q.multiply_elementwise(r)
    ck(J*one==s.zeros(n,1));ck(P*J==J.T*P)
    M=s.diag; A=M(*u)*Q+Q*M(*u)+J
    def split(w):
        v=(I+Q)*w; C=Q.multiply_elementwise(r+2*(w*one.T+one*w.T));D=M(*(C*one))-C
        return v,D
    vv,D=split(w);ck(vv==v);ck(A==L*M(*v)+M(*v)*L-D)
    ck(A*one==L*v)
    for N in (1,2,4,8):
        wN=sum((Q**j*u for j in range(N)),s.zeros(n,1));tail=Q**N*u
        ck(u==L*wN+tail);ck(wN==w-Q**N*w)
        vn,Dn=split(wN);An=L*M(*vn)+M(*vn)*L-Dn
        ck(A==An+M(*tail)*Q+Q*M(*tail))
        ck(Dn*one==s.zeros(n,1))
        f=s.Matrix([rng.randrange(-4,5) for j in range(n)])
        qf=Q*f;f2=f.multiply_elementwise(f)
        ed=s.Matrix([sum(Q[i,j]*(f[i]-f[j])**2 for j in range(n)) for i in range(n)])
        ck(L*f2==2*f.multiply_elementwise(L*f)-ed)
        ck((u.T*P*f2)[0]==(wN.T*P*L*f2+tail.T*P*f2)[0])
        # Exact closed marked trace identity retaining the second arc.
        B=s.Matrix(n,n,lambda i,j:rng.randrange(-2,3));Bstar=P.inv()*B.T*P;m=3;k=2
        def ins(T):return sum(s.trace(B*Q**j*T*Q**(m-1-j)*Bstar*Q**k) for j in range(m))
        ck(ins(A)==ins(L*M(*vn)+M(*vn)*L)-ins(Dn)+ins(M(*tail)*Q+Q*M(*tail)))
        rho=max(abs(a) for a in r+2*(wN*one.T+one*wN.T));hs=s.trace(B*Bstar*Q**k)
        S=(I-Q**(2*m))*(I+Q).inv()
        ck(abs(ins(Dn))<=rho*s.trace(B*S*Bstar*Q**k))
        H=sum(s.Rational(1,j+1) for j in range(m))
        ck(abs(ins(L*M(*vn)+M(*vn)*L))<=2*H*max(abs(a) for a in vn)*hs)
        ck(abs(ins(M(*tail)*Q+Q*M(*tail)))<=2*m*max(abs(a) for a in tail)*hs)
        corr=[(u.T*P*Q**j*u)[0] for j in range(2*N-1)]
        ck((wN.T*P*wN)[0]==sum(min(j+1,2*N-1-j)*a for j,a in enumerate(corr)))
# Exact soft-eigenvalue countercontrol: bounded u, divergent vacuum motion.
for d in (2,4,8,16,32,64,128,256):
    lam=1-s.Rational(1,d);pi=s.Matrix([s.Rational(1,3),s.Rational(2,3)]);P=s.diag(*pi);one=s.ones(2,1);Pi=one*pi.T;Q=Pi+lam*(s.eye(2)-Pi)
    u=s.Matrix([2,-1]);w=d*u;v=(s.eye(2)+Q)*w;f=u/s.sqrt(2)
    ck(Q*f==lam*f);ck((s.eye(2)-Q)*w==u)
    A=s.diag(*u)*Q+Q*s.diag(*u)
    ck(s.simplify((f.T*P*A*f)[0])==2*lam)
    ck(max(abs(a) for a in w)==2*d);ck((s.eye(2)-Q)*v==(s.eye(2)+Q)*u)
# Exact Perron pressure Hessian and full relative-energy drift on an
# exponential edge tilt, with an additional conditional variance fixture.
for _ in range(40):
    pi=s.Matrix([s.Rational(1,9),s.Rational(4,9),s.Rational(4,9)]);P=s.diag(*pi);one=s.ones(3,1);I=s.eye(3);Pi=one*pi.T
    lam=s.Rational(rng.randrange(1,9),10);Q=Pi+lam*(I-Pi);L=I-Q;W=P*Q
    sigma=s.Matrix(3,3,lambda i,j:-rng.randrange(0,7));sigma=sigma+sigma.T
    def ew(A):return sum(W[i,j]*A[i,j] for i in range(3) for j in range(3))
    def ip(a,b):return (a.T*P*b)[0]
    c=ew(sigma);S=sigma-c*s.ones(3);A=Q.multiply_elementwise(S);g=A*one;v=(L+Pi).inv()*g
    tau=s.Matrix(3,3,lambda i,j:rng.randrange(0,4));tau=tau+tau.T
    K1=Q.multiply_elementwise(sigma);K2=Q.multiply_elementwise(sigma.multiply_elementwise(sigma)+tau)
    psi2=ip(one,K2*one)+2*ip(one,K1*v)-c*c
    Ev=ip(v,L*v);V=ew(S.multiply_elementwise(S))
    ck(psi2==ew(tau)+V+2*Ev);ck(psi2>=V+2*Ev)
    f=s.Matrix([2,-1,0]);f=f-one*ip(one,f);f=f/s.sqrt(ip(f,f));eps=1-lam
    ck(Q*f==lam*f);f2=f.multiply_elementwise(f)
    diff2=s.Matrix(3,3,lambda i,j:(f[i]-f[j])**2)
    drift=-ip(f,A*f)
    ck(s.simplify(drift-(ew(S.multiply_elementwise(diff2))/2-ip(v,L*f2)))==0)
    ck(s.simplify(drift**2)<=s.simplify(4*max(a*a for a in f)*eps*psi2))
print(f'{checks} exact rational/symbolic assertions PASS')
