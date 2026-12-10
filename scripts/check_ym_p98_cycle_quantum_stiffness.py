"""P.98 literal graph one-loop cycle stiffness. Exact rational graph algebra;
finite floating-point compact saddle Hessian tests, not a physical RG beta function.
"""
from itertools import combinations
import sympy as s
import numpy as np


def exact(n, edges, expected):
    m=len(edges); B=s.zeros(m,n)
    for k,(i,j) in enumerate(edges): B[k,i]=1; B[k,j]=-1
    L=B.T*B; G=(L+s.ones(n)/n).inv()-s.ones(n)/n
    P=s.eye(m)-B*G*B.T
    assert G*L==s.eye(n)-s.ones(n)/n
    assert P*P==P and P*B==s.zeros(m,n)
    Rs=[(B*G*B.T)[k,k] for k in range(m)]
    assert all(r==s.Rational(n-1,m) for r in Rs)
    Ks=[]
    for i,j in edges:
        A=s.zeros(n);A[i,j]=-1;A[j,i]=1;Ks.append(A)
    W=s.Matrix(m,m,lambda i,j:-s.trace(G*Ks[i]*G*Ks[j]))
    Wp=P*W*P
    C=s.Rational(3,2)*Rs[0]*P+Wp
    assert C.eigenvals()==expected
    assert C*P==C and C==C.T
    print('vertices',n,'edges',m,'cycle rank',P.rank(),'edge resistance',Rs[0], 'W spectrum', Wp.eigenvals(), 'correction spectrum', C.eigenvals(),flush=True)
    return B,G,P,C


def skew(v):
    x,y,z=v; return np.array([[0,-z,y],[z,0,-x],[-y,x,0.]])


def hessian(n,edges,v,t):
    H=np.zeros((3*n,3*n))
    for (i,j),a in zip(edges,v):
        r=np.linalg.norm(a); c=np.cos(t*r); w=(np.sin(t*r)/r)*a if r else a
        I=slice(3*i,3*i+3);J=slice(3*j,3*j+3)
        H[I,I]+=c*np.eye(3); H[J,J]+=c*np.eye(3)
        H[I,J]+=-c*np.eye(3)-skew(w); H[J,I]+=-c*np.eye(3)+skew(w)
    return H[3:,3:]


def mul(a,b):
    return np.r_[a[0]*b[0]-a[1:]@b[1:],a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]


def exp(v):
    r=np.linalg.norm(v);return np.r_[np.cos(r),np.sinc(r/np.pi)*v]


def energy(edges,v,t,x):
    q=[exp(z) for z in x]; c=np.array([1.,-1.,-1.,-1.])
    return sum(1-mul(mul(q[i],exp(t*a)),q[j]*c)[0] for (i,j),a in zip(edges,v))


def cycle(n,edges,word):
    v=np.zeros((len(edges),3))
    for i,j in zip(word,word[1:]):
        if (i,j) in edges:k=edges.index((i,j));v[k,0]+=1
        else:k=edges.index((j,i));v[k,0]-=1
    return v


def test(n,edges,B,P,C,words):
    b=np.array(B,dtype=float); c=np.array(C,dtype=float);h0=hessian(n,edges,np.zeros((len(edges),3)),0)
    ld0=np.linalg.slogdet(h0)[1]; count=0; worst=0.
    rng=np.random.default_rng(369)
    vs=[cycle(n,edges,w) for w in words]
    if n==2:
        v=np.zeros((len(edges),3));v[0,0]=1;v[1,0]=-1;vs.append(v)
    # For these simple constant-amplitude cycles identity is exactly stationary.
    for v in vs:
        assert np.linalg.norm(b.T@v)<1e-13;count+=1
        # exact compact stationarity: sum of the oriented sin vectors vanishes
        t=.03;r=np.linalg.norm(v,axis=1);w=v*np.sinc(t*r/np.pi)[:,None]*t
        assert np.linalg.norm(b.T@w)<1e-13;count+=1
        target=-np.sum(v*(c@v))
        for t in (.02,.01,.005):
            H=hessian(n,edges,v,t);assert np.linalg.eigvalsh(H)[0]>0;count+=1
            val=(np.linalg.slogdet(H)[1]+np.linalg.slogdet(hessian(n,edges,v,-t))[1]-2*ld0)/(2*t*t)
            err=abs(val-target)/max(1.,abs(target));assert err<.001;count+=1;worst=max(worst,err)
    # General noncommuting horizontal variations: reference Hessian only; the
    # leading determinant jet equals the moving saddle jet by conjugation invariance.
    for _ in range(12):
        v=np.array(P,dtype=float)@rng.normal(size=(len(edges),3));v/=np.linalg.norm(v)
        assert np.linalg.norm(b.T@v)<1e-13;count+=1
        target=-np.sum(v*(c@v)); t=.005
        val=(np.linalg.slogdet(hessian(n,edges,v,t))[1]+np.linalg.slogdet(hessian(n,edges,v,-t))[1]-2*ld0)/(2*t*t)
        err=abs(val-target);assert err<1e-5;count+=1;worst=max(worst,err)
        x=rng.normal(size=(n,3));x[0]=0;x/=np.linalg.norm(x);d=1e-4
        fd=(energy(edges,v,t,d*x)+energy(edges,v,t,-d*x)-2*energy(edges,v,t,0*x))/d**2
        assert abs(fd-x[1:].ravel()@hessian(n,edges,v,t)@x[1:].ravel())<2e-6;count+=1
    print('numerical assertions',count,'maximum normalized determinant second-derivative discrepancy',worst,flush=True)
    return count


if __name__=='__main__':
    E=[(0,1)]*6
    B,G,P,C=exact(2,E,{s.Rational(1,4):5,s.Integer(0):1}); k=test(2,E,B,P,C,[])
    E=[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2]
    B,G,P,C=exact(8,E,{s.Rational(15,32):3,s.Rational(71,144):6,s.Rational(23,48):8,s.Integer(0):7})
    k+=test(8,E,B,P,C,[[0,2,4,0],[0,2,1,3,0],[0,2,4,6,0]])
    print('PASS 10 exact matrix/spectrum assertions and',k,'numerical assertions')
