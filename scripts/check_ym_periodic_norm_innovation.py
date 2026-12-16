"""Exact finite transfer controls and physical-clock diagnostic for P.96.
Not Wilson dynamics or a continuum mass-gap proof.
"""
import math
from fractions import Fraction as Q
from itertools import product
import sympy as S
import numpy as np

count = 0

def ck(condition):
    global count
    assert bool(condition), count
    count += 1


def norm_pair(Kl, Kr, Kgap, B, Z, check_innovation=True):
    size = B.rows
    M = sum(B[x,y]**2 * Kr[x,y] / Kl[x,y] for x,y in product(range(size),repeat=2))/Z
    C = S.trace(B.T*B*Kgap)/Z
    ck(M >= C >= 0)
    if check_innovation:
        f = S.Matrix(size,size,lambda x,y:B[x,y]/Kl[x,y])
        I = sum(Kl[x,y]*Kl[x,z]*Kgap[y,z]*(f[x,y]-f[x,z])**2
                for x,y,z in product(range(size),repeat=3))/(2*Z)
        ck(M-C == I)
    return M,C


def system(n):
    a = S.Rational(1,4*n)
    c,s = (1-a*a)/(1+a*a), 2*a/(1+a*a)
    j,u,v,w = [S.Matrix(h)/2 for h in [(1,1,1,1),(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)]]
    u1,v1 = c*u+s*v,c*v-s*u
    J,U,V,W = [h*h.T for h in (j,u1,v1,w)]
    r=S.Rational(1,4); lam=1-4*a; mu=1-a
    q=S.Matrix([1,1]); J2=q*q.T/2; U2=S.eye(2)-J2
    H1=S.diag(1,-1,-1,1)/a; H2=S.diag(1,-1)
    P1=lambda k:J+lam**k*U+r**k*(V+W)
    P2=lambda k:J2+mu**k*U2
    P=lambda k:S.kronecker_product(P1(k),P2(k))
    H=S.kronecker_product(H1,H2)
    ck(c*c+s*s==1)
    ck(J+U+V+W==S.eye(4))
    for X,Y in product((J,U,V,W),repeat=2): ck(X*Y==(X if X==Y else S.zeros(4)))
    ck(P1(1)*S.ones(4,1)==S.ones(4,1))
    ck(all(t>0 for t in P1(1)))
    ck(all(t>0 for t in P2(1)))
    ck(0<r<=lam<mu<1)
    ck((u1.T*H1*u1)[0]==2*c*s/a)
    ck(P1(1)*H1*j==r*H1*j)
    ck(P2(1)*H2*q==mu*H2*q)
    for k in [1,2,n]:
        ck(P1(k+1)==P1(k)*P1(1))
        ck(P2(k+1)==P2(k)*P2(1))
        # True stationary two-point of the high-mode mark, no slow vacuum matrix element.
        ck((j.T*H1*P1(k)*H1*j)[0]==r**k/a**2)
    return P,H


def limit_formula(p, tau=.25, b=.25):
    L=2*tau+b
    r1=math.exp(-4*L); q1=math.exp(-4*p)
    r2=math.exp(-L); q2=math.exp(-p)
    A=math.exp(-tau)*(1-math.exp(-b))
    M1=16*r1*r1*(1-q1)/((1-r1*r1)*(1+q1))
    M2=2*A*A*(1-math.exp(-(p-L)))/((1-r2)*(1+q2))
    C1=16*q1/(1+q1)
    C2=A*A*(1+math.exp(-(p-2*L)))/(1+q2)
    return M1*M2,C1*C2


def numerical(n,p):
    a=1/(4*n); d=b=n; l=3*n; N=4*n*p
    c,s=(1-a*a)/(1+a*a),2*a/(1+a*a)
    j,u,v,w=[np.array(h,dtype=float)/2 for h in [(1,1,1,1),(1,1,-1,-1),(1,-1,1,-1),(1,-1,-1,1)]]
    U=np.outer(c*u+s*v,c*u+s*v); J=np.outer(j,j); R=np.eye(4)-U-J
    J2=np.ones((2,2))/2; U2=np.eye(2)-J2
    r=.25; lam=1-4*a; mu=1-a
    P1=lambda k:J+lam**k*U+r**k*R
    P2=lambda k:J2+mu**k*U2
    P=lambda k:np.kron(P1(k),P2(k))
    H1=np.diag([1,-1,-1,1])/a; H2=np.diag([1,-1])
    # Evaluate the physical B in its energy projectors, avoiding a cancellation
    # of O(1/a) entries on a large n. H1 couples vacuum only to fast w.
    v1=c*v-s*u; u1=c*u+s*v
    W=np.outer(w,w); V=np.outer(v1,v1)
    projs=(J,U,V,W); eig=(1,lam,r,r)
    def marked1(i,k):
        out=np.zeros((4,4))
        # H1 maps j<->w/a, u<->v/a. Other cross blocks are identically zero.
        out+=(r**k*np.outer(j,w)+r**i*np.outer(w,j))/a
        out+=(2*c*s*lam**(i+k)*U-2*c*s*r**(i+k)*V)/a
        out+=(c*c-s*s)/a*(lam**i*r**k*np.outer(u1,v1)+r**i*lam**k*np.outer(v1,u1))
        return out
    B=np.kron(marked1(d,d+b),P2(d)@H2@P2(d+b))-np.kron(marked1(d+b,d),P2(d+b)@H2@P2(d))
    Z=np.trace(P(N)); kl=P(l)
    M=np.sum(B*B*P(N-l)/kl)/Z
    C=np.trace(B.T@B@P(N-2*l))/Z
    # For large p the tiny trace can be rounded by a matrix product;
    # only compare mesh convergence at p=2,4 in this diagnostic.
    return M,C


def run():
    # Same-period three-pin identity for literal local marks and actual contrasts.
    for n in (3,4,6,8,12):
        P,H=system(n)
        d=b=n; l=3*n
        B=P(d)*H*P(d+b)-P(d+b)*H*P(d)
        ck(B.T==-B)
        ck(B!=S.zeros(8))
        for N in (2*l,8*n,16*n):
            Z=S.trace(P(N)); ck(S.trace(B*P(N-l))==0)
            M,C=norm_pair(P(l),P(N-l),P(N-2*l),B,Z)
            if N==2*l: ck(M==C)
            else: ck(M>C)
    # General signed noncommuting interval kernels (not only the skew class).
    P,H=system(3)
    for d,b in product((1,2),repeat=2):
        l=2*d+b; N=2*l+3
        for B in (P(d)*H*P(d+b), P(d)*H*P(d+b)-P(d+b)*H*P(d)):
            norm_pair(P(l),P(N-l),P(N-2*l),B,S.trace(P(N)))
    print(f'PASS: {count} exact rational assertions')
    for p in (2,4):
        m0,c0=limit_formula(p)
        for n in (32,128,512,2048):
            M,C=numerical(n,p)
            assert M>0 and C>0
            print(f'p={p} n={n:4d}: M={M:.9g} C={C:.9g} M/C={M/C:.6g}')
        assert abs(M/m0-1)<.02 and abs(C/c0-1)<.02
        print(f'p={p} analytic inner limits: M={m0:.9g} C={c0:.9g}')
    m2,c2=limit_formula(2); m8,c8=limit_formula(8)
    assert m8>m2 and c8<c2 and m8/c8>1e10
    print(f'p=8 analytic inner limits: M={m8:.9g} C={c8:.9g} M/C={m8/c8:.6g}')
    print('PASS: 8 floating mesh diagnostics; physical limits analytical, not interval-certified')

if __name__=='__main__': run()
