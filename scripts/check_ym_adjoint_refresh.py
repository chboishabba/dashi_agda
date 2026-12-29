"""TG70: exact compact adjoint geometry and conditional refresh diagnostics."""
import itertools as it
from collections import Counter
import math
import numpy as np
import sympy as S
from scipy.special import ive, roots_jacobi

n = 0
def check(ok):
    global n
    assert ok
    n += 1

# The SU2 adjoint action is a real rotation; its defect is transverse.
x,y,z,c = S.symbols('x y z c', real=True)
v = S.Matrix([x,y,z]); I = S.eye(3)
C = S.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])
R = (c*c-v.dot(v))*I+2*v*v.T+2*c*C
for entry in (I-R).T*(I-R)-4*(v.dot(v)*I-v*v.T):
    check(S.rem(S.expand(entry), c*c+v.dot(v)-1,c)==0)
# Radial Bessel ODE comparison with t/(t+4).
t = S.symbols('t',positive=True); b=t/(t+4)
check(S.factor(1-3*b/t-b*b-S.diff(b,t)-5*t/(t+4)**2)==0)
# Two-axis transverse eigenvalue product on their span.
a,b,d = S.symbols('a b d',real=True)
check(S.expand((a+b)**2-((a-b)**2+4*a*b*d*d)-4*a*b*(1-d*d))==0)
# Every spatial xy plaquette has four edges; each xy edge occurs twice.
for L in (3,4,5,6):
    def sh(p,i): return tuple((x+int(j==i))%L for j,x in enumerate(p))
    count=Counter(); opp=set()
    for p in it.product(range(L),repeat=3):
        edges=((p,0),(sh(p,0),1),(sh(p,1),0),(p,1))
        count.update(edges); opp.add(edges[2])
        check(len(set(edges))==4)
    check(len(opp)==L**3)
    check(len(count)==2*L**3)
    check(set(count.values())=={2})
# Exact integer signed rotations and vectors: loop transport telescopes.
rot=[]
for p in it.permutations(range(3)):
    for s in it.product((-1,1),repeat=3):
        A=np.eye(3,dtype=int)[:,p]*np.array(s)
        if round(np.linalg.det(A))==1: rot.append(A)
rng=np.random.default_rng(369)
for _ in range(1024):
    A=[rot[i] for i in rng.integers(0,len(rot),4)]
    f=rng.integers(-4,5,(4,3)); P=np.eye(3,dtype=int); ds=[]
    for j in range(4):
        ds.append(P@(f[j]-A[j]@f[(j+1)%4])); P=P@A[j]
    v=f[0]-P@f[0]
    check(np.array_equal(v,sum(ds)))
    check(v@v<=4*sum(w@w for w in ds))
# Uniform adjoint contraction Bessel diagnostic (not an interval proof).
for t0 in np.r_[0.,np.geomspace(1e-5,1e5,101)]:
    r=0. if t0==0 else ive(3,t0)/ive(1,t0)
    m_over_t=.25 if t0==0 else ive(2,t0)/ive(1,t0)/t0
    check(0<=r<=1 and abs(1-r-4*m_over_t)<2e-12)
    check(m_over_t+1e-13>=1/(t0+4))
# Continuous S3 quadrature of arbitrary noncentral rotations and adaptive f.
# Radial Jacobi weight sqrt(1-c^2); uniform sphere tensor quadrature.
c,w=roots_jacobi(40,.5,.5); u,wu=np.polynomial.legendre.leggauss(8)
phi=np.arange(16)*2*np.pi/16
nvec=np.array([[np.sqrt(1-z*z)*np.cos(p),np.sqrt(1-z*z)*np.sin(p),z] for z in u for p in phi])
wn=np.repeat(wu/2/len(phi),len(phi)); Q=np.concatenate([np.broadcast_to(c[:,None,None],(len(c),len(nvec),1)),np.sqrt(1-c[:,None,None]**2)*nvec[None,:,:]],axis=2).reshape(-1,4)
for t0 in (0.,.25,1.,4.,16.,32.):
    wt=(w*np.exp(t0*(c-1)))[:,None]*wn[None,:]; wt=wt.ravel()/wt.sum()
    v=Q[:,1:]; C=np.zeros((len(v),3,3)); C[:,0,1]=-v[:,2]; C[:,0,2]=v[:,1]; C[:,1,0]=v[:,2]; C[:,1,2]=-v[:,0]; C[:,2,0]=-v[:,1]; C[:,2,1]=v[:,0]
    R=(2*Q[:,0]**2-1)[:,None,None]*np.eye(3)+2*v[:,:,None]*v[:,None,:]+2*Q[:,0,None,None]*C
    r=0. if t0==0 else ive(3,t0)/ive(1,t0)
    check(np.max(abs(np.einsum('n,nij->ij',wt,R)-r*np.eye(3)))<1e-11)
    for A in rot[::4]:
        M=np.eye(3)-R@A; eta=8/(t0+4)
        for _ in range(4):
            f=Q@rng.normal(size=(4,3))+rng.normal(size=3)
            mean=wt@f; V=wt@np.sum((f-mean)**2,axis=1); N=wt@np.sum(f*f,axis=1)
            D=wt@np.sum(np.einsum('nij,nj->ni',M,f)**2,axis=1)
            Dmean=wt@np.sum(np.einsum('nij,j->ni',M,mean)**2,axis=1)
            check(Dmean+1e-10>=eta*(mean@mean))
            check(eta*N<=2*D+(8+eta)*V+1e-10)
# Actual adaptive plaquette axis: zero loop defect but constant neutral intensity.
    f=v/np.linalg.norm(v,axis=1)[:,None]
    check(np.max(abs(np.einsum('nij,nj->ni',np.eye(3)-R,f)))<1e-12)
    check(np.max(abs(np.sum(f*f,axis=1)-1))<1e-12)
    check(np.linalg.norm(wt@f)<1e-12)
print(f'{n} controls PASS')
