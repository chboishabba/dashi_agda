#!/usr/bin/env python3
"""Original periodic two-arc conditional-loss identities; finite controls only."""
from fractions import Fraction as F
from random import Random
from itertools import product
import numpy as np
from scipy.special import ive


def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def tr(a):
    return sum(a[i][i] for i in range(len(a)))

def sub(a,b):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]

def exact():
    rng=Random(408); count=0
    for n in (2,3,4):
        for _ in range(12):
            B=[[F(rng.randrange(1,6),10) for j in range(n)] for i in range(n)]
            K=mm(B,list(zip(*B))); H=[[F(rng.randrange(-4,5)) if i==j else F(0) for j in range(n)] for i in range(n)]
            u,v,b=1,rng.randrange(1,5),2
            m=u+v+b; M=2*(m+b)
            ks=[[[F(i==j) for j in range(n)] for i in range(n)]]
            for k in range(M+2*b):ks.append(mm(ks[-1],K))
            p=sub(mm(mm(ks[u],H),ks[v+b]),mm(mm(ks[u+b],H),ks[v]))
            Z=tr(ks[M]); w=ks[m]
            def N(r,s):
                h=mm(mm(ks[r],p),ks[s]); l=ks[m+r+s]; d=ks[M-m-r-s]
                return sum(h[i][j]**2*d[i][j]/l[i][j] for i,j in product(range(n),repeat=2))/Z
            def variance(r,s):
                h=mm(mm(ks[r],p),ks[s]); l=ks[m+r+s]; d=ks[M-m-r-s]
                return sum(w[i][j]*ks[r][x][i]*ks[s][j][y]*d[x][y]*(p[i][j]/w[i][j]-h[x][y]/l[x][y])**2 for i,j,x,y in product(range(n),repeat=4))/Z
            N0=N(0,0); mid=N(b//2,b//2); left=N(b,0); right=N(0,b)
            t=2*u+2*b
            def C(k):return tr(mm(mm(mm(H,ks[k]),H),ks[M-k]))/Z
            D=C(t-b)-2*C(t)+C(t+b)
            E=C(t-2*b)-4*C(t-b)+6*C(t)-4*C(t+b)+C(t+2*b)
            assert D==mid and E==left+right-2*mid and E>=0;count+=3
            for r,s in product(range(b+1),repeat=2):
                assert N0-N(r,s)==variance(r,s)>=0;count+=1
                if r<b:assert N(r+1,s)<=N(r,s);count+=1
                if s<b:assert N(r,s+1)<=N(r,s);count+=1
            assert E==2*variance(b//2,b//2)-variance(b,0)-variance(0,b);count+=1
            # Literal midpoint bridge, not a variance of the unconditioned local mark.
            first=[[ks[b][i][j]*(H[i][i]-H[j][j]) for j in range(n)] for i in range(n)]
            second=[[ks[2*b][i][j]*(H[i][i]+H[j][j])-2*sum(ks[b][i][k]*H[k][k]*ks[b][k][j] for k in range(n)) for j in range(n)] for i in range(n)]
            assert mm(mm(ks[u],first),ks[v])==p;count+=1
            z=mm(mm(ks[u],second),ks[v]);assert sum(x*x for row in z for x in row)/Z==E;count+=1
            # The two endpoint terms and the interior mean must be combined.
            assert sub(mm(ks[b],p),mm(p,ks[b]))==[[-x for x in row] for row in z];count+=1
            z0=tr(ks[2*m]); z2=tr(ks[M+2*b]); c=z0/Z
            pi=lambda i,j:w[i][j]*ks[m+2*b][i][j]/Z
            nu=lambda i,j:w[i][j]**2/z0
            rho=lambda i,j:c*ks[m+2*b][i][j]/w[i][j]
            assert sum(pi(i,j) for i,j in product(range(n),repeat=2))==1;count+=1
            assert sum(nu(i,j)*(rho(i,j)-1)**2 for i,j in product(range(n),repeat=2))==z0*z2/Z**2-1;count+=1
            S=sum(x*x for row in p for x in row)/Z
            defect=sum(nu(i,j)*(rho(i,j)-c)*(p[i][j]/w[i][j])**2 for i,j in product(range(n),repeat=2))
            assert N0-mid==S-mid+defect;count+=1
    print('PASS',count,'exact periodic cell, conditional variance and closure controls')
    return count


def slow():
    count=0
    # Two-state reversible physical transfer with lambda=(1-eps) per physical unit.
    # Integer mesh subdivisions use lambda_a=lambda**a and give the same powers.
    u=v=2; b=2; m=u+v+b; M=2*(m+b)
    for eps in (F(1,10),F(1,100),F(1,1000),F(1,10000)):
        l=1-eps; z=1+l**M; z0=1+l**(2*m); z2=1+l**(M+2*b)
        p=l**u*(1-l**b); D=2*p*p*l**b/z
        N=2*p*p*(1-l**(m+2*b))/(1-l**m)/z
        E=D*(l**b+1/l**b-2); chi=z0*z2/z**2-1
        # Fraction of the short-period law on opposite endpoints.
        nuopp=(1-l**m)**2/(2*z0); f2=(2*p/(1-l**m))**2
        rhoopp=z0/z*(1-l**(m+2*b))/(1-l**m)
        cov=nuopp*(rhoopp-1)*f2
        var=nuopp*(1-nuopp)*f2*f2
        assert cov*cov==chi*var;count+=1
        assert N-D>0 and E>0 and chi>0;count+=3
        print('slow eps',float(eps),'cell loss/D',float((N-D)/D),'relative E/D',float(E/D),'chi',float(chi),'closure covariance/D',float(cov/D))
    print('PASS',count,'exact slow and sharp likelihood controls')
    return count


def native():
    count=0
    for beta,n in ((1.,10),(4.,18),(12.,30)):
        theta=np.arange(1,n+1)*np.pi/(n+1); weight=2*np.sin(theta)**2/(n+1)
        basis=np.sqrt(weight[:,None])*np.sin(theta[:,None]*np.arange(1,n+1))/np.sin(theta[:,None])
        j=np.arange(n); c=ive(j+1,beta)/ive(1,beta); M0=np.exp(-beta*(1-np.cos(theta))/2)
        K=M0[:,None]*((basis*c**4)@basis.T)*M0[None,:]; K/=np.linalg.eigvalsh(K)[-1]
        assert np.min(K)>0;count+=1
        H=np.diag(np.cos(theta)); u,v,b=1,3,2; m=u+v+b; M=2*(m+b)
        ks=[np.linalg.matrix_power(K,r) for r in range(M+1)]
        p=ks[u]@H@ks[v+b]-ks[u+b]@H@ks[v]; Z=np.trace(ks[M]); t=2*u+2*b
        def N(r,s):return np.sum((ks[r]@p@ks[s])**2*ks[M-m-r-s]/ks[m+r+s])/Z
        def C(r):return np.trace(H@ks[r]@H@ks[M-r])/Z
        D=N(1,1); E=N(2,0)+N(0,2)-2*D
        assert abs(D-(C(t-b)-2*C(t)+C(t+b)))<1e-12;count+=1
        assert abs(E-(C(t-2*b)-4*C(t-b)+6*C(t)-4*C(t+b)+C(t+2*b)))<1e-12;count+=1
        assert min(N(0,0)-N(2,0),N(0,0)-N(0,2),N(0,0)-D,E)>=-1e-13;count+=1
        print('SU2 loop',beta,'D',D,'cell loss/D',(N(0,0)-D)/D,'relative E/D',E/D)
    print('PASS',count,'finite SU2 loop diagnostics; not continuum-certified')
    return count


if __name__=='__main__':
    print('TOTAL',exact()+slow()+native())
