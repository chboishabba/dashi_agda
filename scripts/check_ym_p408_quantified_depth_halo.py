"""BA72-75: finite exact controls of depth-parametrized halo budgets.
No Wilson integration, uniform-in-physical-depth or gap certification.
"""
from fractions import Fraction as Q
from math import factorial, comb
from itertools import product
import sympy as S


def inverse_controls():
    n=0
    # Nonconstant positive chain with exact rational inverse and finite propagation.
    for j in range(1,7):
        K=2**j; size=11; m=S.Rational(1,K); H=m*S.eye(size)
        for i in range(size-1):
            v=S.zeros(size,1);v[i]=1;v[i+1]=-1
            H+=S.Rational(1+(i+j)%3,3)*K*(v*v.T)
        B=5*K; R=S.eye(size)-H/B; G=H.inv()
        # Row cap of H; R nonnegative and row sum 1-m/B in this fixture.
        for i in range(size):
            assert sum(abs(H[i,k]) for k in range(size))<=B;n+=1
            assert sum(R[i,k] for k in range(size))==1-m/B;n+=1
            for k in range(size):
                assert R[i,k]>=0;n+=1
                if abs(i-k)>1:assert R[i,k]==0;n+=1
                assert abs(G[i,k]) <= (1-m/B)**abs(i-k)/m;n+=1
    return n


def witness_controls():
    n=0
    # Actual integer terminal-block indexing in four dimensions; a bounded
    # terminal patch covers O(2^(4J)) fine sites but a fine site sees O(1) roots.
    for J in range(1,9):
        L=2**J
        for N in (3,4,7):
            for r in (0,1,2):
                radius=min(2*r+1,N)
                for x in (0,L-1,L,L*N-1):
                    hits=sum(min((x//L-b)%N,(b-x//L)%N)<=r for b in range(N))
                    assert hits==radius;n+=1
                    assert hits**4<= (2*r+1)**4;n+=1
                assert (radius*L)**4<= (2*r+1)**4 * 2**(4*J);n+=1
    return n


def radius_controls():
    n=0
    # A geometric tail with depth-dependent rate; exact generating function
    # majorant for the weighted radius moment, including the polynomial shell.
    for J in range(1,9):
        K=2**J; t=1-Q(1,K); z=1+Q(1,8*K); u=t*z*z
        assert 0<=u<=1-Q(1,2*K);n+=1
        for r in range(65):
            assert (1+r)**8<=factorial(8)*comb(r+8,8);n+=1
        finite=sum(Q((1+r)**8)*u**r for r in range(65))
        cap=Q(factorial(8))/(1-u)**9
        assert finite<=cap<=factorial(8)*(2*K)**9;n+=1
        # Illustrative sparse exponent vs polynomial radius budget, not source constants.
        beta=K**8
        assert (K**3 > 17*J)==(J>=2);n+=1
    # Fixed exponent allocation for near/far splitting.
    assert -Q(1,2)+Q(1,32)+Q(1,8)+Q(1,16)<-Q(1,4);n+=1
    return n


def retained_controls():
    n=0; states=list(product(range(2),repeat=5))
    for seed in range(1,7):
        p={x:Q(1+(seed+sum((i+1)*v for i,v in enumerate(x))**2)%17) for x in states}
        Z=sum(p.values());p={x:v/Z for x,v in p.items()}
        f={x:Q((1+seed)*x[0]+x[1]*x[3]-x[4]) for x in states}
        g={x:Q(x[2]+3*x[4]-x[0]*x[1]) for x in states}
        def project(F,j):
            a={};b={}
            for x,w in p.items():
                k=x[:j];a[k]=a.get(k,Q(0))+w*F[x];b[k]=b.get(k,Q(0))+w
            return {x:a[x[:j]]/b[x[:j]] for x in states}
        def dot(F,G):return sum(p[x]*F[x]*G[x] for x in states)
        def sub(F,G):return {x:F[x]-G[x] for x in states}
        for scale in (1,16,256):
            F={x:scale*f[x] for x in states};G={x:scale*g[x] for x in states}
            cum=Q(0)
            for j in range(5,0,-1):
                a,b=project(F,j),project(G,j);c,d=project(F,j-1),project(G,j-1)
                r,s=sub(a,c),sub(b,d)
                assert dot(r,d)==0 and dot(c,s)==0;n+=2
                assert dot(a,b)-dot(c,d)==dot(r,s);n+=1
                assert dot(r,r)*dot(s,s)>=dot(r,s)**2;n+=1
                cum+=dot(r,s)
                assert cum==dot(F,G)-dot(c,d);n+=1
    return n


if __name__=='__main__':
    a,b,c,d=inverse_controls(),witness_controls(),radius_controls(),retained_controls()
    print('exact inverse/propagation',a)
    print('four-dimensional root/witness incidences',b)
    print('depth-dependent radius moments and exponents',c)
    print('original calibrated mark projection',d)
    print('PASS',a+b+c+d,'finite exact assertions; no continuous Wilson test')
