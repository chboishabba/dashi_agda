"""BA21-23 finite exact bridge controls and generated-action localisation checks.
Finite quadrature is not certified continuous Haar integration or a gap proof.
"""
from fractions import Fraction as F
from itertools import product
from math import log, tanh
import numpy as np
from scipy.integrate import quad


def mul(a,b):
    return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def exact():
    count=0
    for rho in (F(1,5), F(1,2), F(3,4)):
        K=[[(1+rho)/2,(1-rho)/2],[(1-rho)/2,(1+rho)/2]]
        for M in (7,9):
            for twist in (0,1):
                for seed in range(12):
                    w=[(F(1+((seed+3*t)%5),3), F(1+((2*seed+t)%7),4)) for t in range(M)]
                    for t in range(M):
                        B=[[F(1),F(0)],[F(0),F(1)]]
                        for j in range(M):
                            P=K if j!=M-1 or not twist else [row[::-1] for row in K]
                            D=[[w[j][0],F(0)],[F(0),w[j][1]]]
                            if j==t: D[1][1]=F(0)
                            B=mul(B,mul(D,P))
                        a=B[0][0]+B[1][1]
                        B=[[F(1),F(0)],[F(0),F(1)]]
                        for j in range(M):
                            P=K if j!=M-1 or not twist else [row[::-1] for row in K]
                            B=mul(B,mul([[w[j][0],F(0)],[F(0),w[j][1]]],P))
                        z=B[0][0]+B[1][1]; p=a/z
                        for R in range(1,(M-1)//2+1):
                            js=[(t+d)%M for d in range(-R,R+1)]
                            # Exact open bridge: each edge retains its actual seam twist.
                            left=[F(1,2)]*2
                            for j in js[:R]:
                                P=K if j!=M-1 or not twist else [row[::-1] for row in K]
                                left=[sum(left[i]*w[j][i]*P[i][k] for i in range(2)) for k in range(2)]
                            right=[F(1)]*2
                            for j in reversed(js[R:-1]):
                                P=K if j!=M-1 or not twist else [row[::-1] for row in K]
                                jj=(j+1)%M
                                right=[sum(P[i][k]*w[jj][k]*right[k] for k in range(2)) for i in range(2)]
                            masses=[left[i]*w[t][i]*right[i] for i in range(2)]
                            phat=masses[0]/sum(masses)
                            assert abs(p-phat)<=2*rho**R;count+=1
    print('PASS exact rational ring/open marginal bounds:',count)


def numeric():
    rng=np.random.default_rng(369);count=0;worst=0.;rat=0.
    # SU2 quaternion quadrature nodes; arbitrary fixed site fields and orthogonal seam twist.
    # This tests the same positive-kernel algebra on a finite Haar quadrature, not continuum accuracy.
    for beta in (.25,.75,1.5,2.3):
        x=rng.normal(size=(24,4));x/=np.linalg.norm(x,axis=1)[:,None]
        O=np.diag([1,1,-1,-1]);K=np.exp(beta*(x@x.T))/len(x);Ktw=np.exp(beta*(x@O@x.T))/len(x)
        M=13; kernels=[K]*(M-1)+[Ktw]
        for trial in range(3):
            v=x@rng.normal(size=(M,4)).T
            v=v/np.maximum(1,np.max(abs(v),axis=0)/4)
            v=v.T
            def matrices(u):return [np.exp(u*v[t])[:,None]*kernels[t] for t in range(M)]
            def partition(u):
                B=np.eye(len(x))
                for A in matrices(u):B=B@A
                return np.trace(B)
            def means(u):
                As=matrices(u);out=[]
                for t in range(M):
                    B=np.eye(len(x))
                    for j in range(M):B=B@As[(t+j)%M]
                    out.append(np.dot(np.diag(B),v[t])/np.trace(B))
                return np.array(out)
            def local(u,R):
                weights=np.exp(u*v);out=[]
                for t in range(M):
                    l=np.ones(len(x));r=np.ones(len(x))
                    for j in range(t-R,t):
                        j%=M;l=(l*weights[j])@kernels[j]
                    for j in reversed(range(t,t+R)):
                        j%=M;r=kernels[j]@(weights[(j+1)%M]*r)
                    w=l*weights[t]*r;out.append(np.dot(w,v[t])/w.sum())
                return np.array(out)
            s=beta;actual=log(partition(s)/partition(0));rho=tanh(beta)
            val=quad(lambda u:means(u).sum(),0,s,epsabs=1e-10)[0]
            assert abs(actual-val)<1e-8;count+=1;worst=max(worst,abs(actual-val))
            for R in (1,2,3,4,5):
                for u in (0,s/2,s):
                    err=np.max(abs(means(u)-local(u,R)))
                    assert err<=16*rho**R+1e-10;count+=1
                approx=quad(lambda u:local(u,R).sum(),0,s,epsabs=1e-10)[0]
                bound=16*s*M*rho**R
                assert abs(actual-approx)<=bound+1e-8;count+=1
                rat=max(rat,abs(actual-approx)/bound)
    print('PASS numerical positive SU2-quaternion quadrature checks:',count)
    print('maximum exact derivative integral residual (finite quadrature):',worst)
    print('maximum localisation error / analytic bound:',rat)


if __name__=='__main__':exact();numeric()
