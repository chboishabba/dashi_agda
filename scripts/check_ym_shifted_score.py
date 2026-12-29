"""TG127. Exact finite checks for three cuts, shifted grids and filtered pairings."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from collections import defaultdict
import sympy as sp
count=0
def ck(ok):
    global count
    assert ok
    count+=1

# All eight-edge paths of a positive transfer at t=e^s; actual centered
# magnetic score. Three left cut locations 0,-1,-2. F=X0-X2.
# Use 12 steps so F=X1-X3 is strictly inside all three half intervals.
N=12
paths=list(product((0,1),repeat=N))
for t in [1,2,3]:
    K=sp.Matrix([[3,t],[t,2*t*t]])
    A=sp.diag(0,1)
    Kp=A*K+K*A
    P=[sp.eye(2)]
    J=[sp.zeros(2)]
    for _ in range(N):
        J.append(J[-1]*K+P[-1]*Kp)
        P.append(P[-1]*K)
    Z=int(P[N].trace())
    mu=[int(prod(K[w[i-1],w[i]] for i in range(N))) for w in paths]
    ck(sum(mu)==Z)
    def mean(x):
        return Q(sum(v*p for v,p in zip(x,mu)),Z)
    F=[w[1]-w[3] for w in paths]
    G=[[w[(-2*r-1)%N]-w[(-2*r-3)%N] for w in paths] for r in range(3)]
    score=[2*sum(w) for w in paths]
    ck(mean(score)==Q(J[N].trace(),Z))
    vals=[]; dots=[]
    for r in range(3):
        def ins(i):
            return P[i]*A*P[6-i],J[i]*A*P[6-i]+P[i]*A*J[6-i]
        x,dx=ins(1+r)
        y,dy=ins(3+r)
        H=x-y
        Hp=dx-dy
        val=Q(sum(u*u for u in H),Z)
        dot=Q(2*sum(u*v for u,v in zip(H,Hp)),Z)-val*mean(score)
        fg=[a*b for a,b in zip(F,G[r])]
        ck(mean(fg)==val)
        ck(mean([a*b for a,b in zip(fg,score)])-val*mean(score)==dot)
        vals.append(val); dots.append(dot)
    D=vals[1]; E=vals[0]+vals[2]-2*D
    dD=dots[1]; dE=dots[0]+dots[2]-2*dD
    ck(D>0 and E>0)
    for eps in [D/16,Q(1,5)]:
        M=D+E/4
        R=(E+eps)/(M+eps)
        H=[(1-R/4)*(a+c-2*b)-R*b for a,b,c in zip(*G)]
        ck(mean([a*b for a,b in zip(F,H)])==eps*(R-1))
        for I in [(1,2,3),(0,1,2,3,4)]:
            u=[2*sum(w[i] for i in I) for w in paths]
            v=[a-b for a,b in zip(score,u)]
            a0,b0=mean(u),mean(v)
            left=mean([f*h*(a-a0) for f,h,a in zip(F,H,u)])
            right=mean([f*h*(b-b0) for f,h,b in zip(F,H,v)])
            ck((left+right)/(E+eps)==dE/(E+eps)-(dD+dE/4)/(M+eps))
print('three-cut checkpoint',count,flush=True)

# Every short cyclic interval misses one of the alternating seam lists.
for ell in range(2,9):
    for side in range(6*ell,12*ell+1):
        m=side//(2*ell)
        seams=[(i*side)//(2*m) for i in range(2*m)]
        ck(all(ell<=(seams[(i+1)%(2*m)]-x)%side<=2*ell for i,x in enumerate(seams)))
        for start in range(side):
            window={(start+j)%side for j in range(ell)}
            ck(any(window.isdisjoint(seams[i::2]) for i in (0,1)))
print('geometry checkpoint',count,flush=True)

# Noncommuting projections for a nearest-neighbour Gibbs ring. Work in
# its invariant linear spin span. Products act in the actual covariance metric.
for N in (32,48,64):
    for lam in [Q(1,3),Q(4,5),Q(99,100)]:
        c=lam/(1+lam**2)
        C=[(lam**j+lam**(N-j))/(1+lam**N) for j in range(N)]
        def P(x,i):
            y=x[:]; y[i]=0
            y[i-1]+=c*x[i];y[(i+1)%N]+=c*x[i]
            return y
        order=list(range(0,N,2))+list(range(1,N,2))
        def V(x,rev=False):
            for i in (order[::-1] if rev else order):
                x=P(x,i)
            return x
        def Rop(x): return V(V(x),True)
        def dot(x,y):
            return sum(a*b*C[(i-j)%N] for i,a in enumerate(x) if a
                       for j,b in enumerate(y) if b)
        def add(x,y,a=1,b=1):return [a*v+b*w for v,w in zip(x,y)]
        def poly(x,n):
            z=sp.Symbol('z')
            h=sp.Poly(sp.chebyshevt(n,8*z/3-1)/sp.chebyshevt(n,sp.Rational(5,3)),z)
            p=[0]*N
            for v in h.all_coeffs():
                p=add(Rop(p),x,1,Q(v))
            return p
        f=[1,-1,2]+[0]*(N-3)
        g=[0]*(N//2)+[2,1,-3]+[0]*(N//2-3)
        for n in range(1,N//16+1):
            x=poly(f,n); y=poly(g,n)
            h=V(x); k=V(y)
            ck(dot(h,k)==dot(f,g))
            ck(dot(h,h)<=dot(x,x)<=dot(f,f))
            inc=[add(h,P(h,i),1,-1) for i in range(N)]
            ck(sum(dot(a,a) for a in inc)<=4*(dot(x,x)-dot(h,h)))
            ck(dot(x,Rop(x))==dot(h,h))
            ck(dot(x,x)-dot(h,h)<=dot(h,h)/3+dot(f,f)/Q(sp.chebyshevt(n,sp.Rational(5,3)))**2)
print(count,'exact checks PASS')
# Arbitrary bulk insertion between two filtered signed marks. Periodic
# zero-field spin correlations from the two edge-set solutions on a cycle.
for lam in (Q(1,3),Q(4,5),Q(99,100)):
    N=64
    c=lam/(1+lam**2)
    h=V(poly(f,2)); k=V(poly(g,2))
    def four(i,j,a,b):
        u,v,w,z=sorted([i,j,a,b])
        d=v-u+z-w
        return (lam**d+lam**(N-d))/(1+lam**N)
    def ins(x,y,a,b):
        return sum(r*s*four(i,j,a,b) for i,r in enumerate(x) if r
                   for j,s in enumerate(y) if s)
    for i,j in product((14,15,16,17,47,48,49),repeat=2):
        ck(ins(h,k,i,j)==ins(f,g,i,j))
print(count,'incl. bulk response PASS')
