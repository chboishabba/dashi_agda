"""TG173. Electric representation cuts on the Wilson square.
Reuse check_ym_p408_positive_transfer.py fusion and TG167 conventions.
Wilson DOI 10.1103/PhysRevD.10.2445, Peter-Weyl DOI 10.1007/BF01475409.
"""
from math import exp, sqrt, cosh, asinh
import numpy as np
import sympy as s
from scipy.special import ive
from check_ym_p408_positive_transfer import fuse_with_weight

x,t=s.symbols('x t', positive=True)
rate=x*s.asinh(x)-s.sqrt(1+x*x)+1
assert s.simplify(rate.diff(x)-s.asinh(x))==0
assert s.simplify(x*s.asinh(x)-s.cosh(s.asinh(x))+1-rate)==0
for j in range(80):
    w=list(range(-j,j+1,2))
    assert 3*sum(i*i for i in w)==len(w)*j*(j+2)
    for k in range(1,10):
        assert 3**k*sum(i**(2*k) for i in w)>=len(w)*(j*(j+2))**k
print('checkpoint: rate and 720 exact SU2 moment checks',flush=True)

def cost(beta,r):
    return 2*exp(beta*(cosh(asinh(r/beta))-1)-r*asinh(r/beta))

def square(beta,n,cut):
    # Magnetic half M and normalized electric spectrum on the character basis.
    b=[2*(j+1)*ive(j+1,beta/2)/(beta/2) for j in range(2*n)]
    M=np.array([[float(fuse_with_weight(i,j,b)) for j in range(n)] for i in range(n)])
    e=(ive(np.arange(1,n+1),beta)/ive(1,beta))**4
    K=(M*e)@M.T
    B=(M[:,:cut]*e[:cut])@M[:,:cut].T
    scale=np.linalg.eigvalsh(K)[-1]
    K,B=K/scale,B/scale
    H=(np.eye(n,k=1)+np.eye(n,k=-1))/2
    assert np.linalg.norm(K@B-B@K)>1e-12
    assert np.linalg.eigvalsh(K-B)[0]>-1e-14
    # Failure of Loewner monotonicity for the padded powers
    assert np.linalg.eigvalsh(K@K-B@B)[0]<-1e-12
    p=np.linalg.matrix_power
    u,v,d=1,2,2
    L=u+v+2*d
    N=2*L
    Z=np.trace(p(K,N))
    def pair(A):
        def I(k): return p(A,k)@H@p(A,L-k)/sqrt(Z)
        return I(u+1)-I(u+3),I(u)-2*I(u+2)+I(u+4)
    X,Y=pair(K)
    U,V=pair(B)
    # On the square all four labels coincide. Tilt all four links.
    t0=asinh(cut/beta)
    eps=(exp(beta*(cosh(t0)-1))*(cut+1)*np.sinh(t0)/np.sinh((cut+1)*t0))**4
    sn=lambda A: (np.sum(abs(np.linalg.eigvalsh(A))**N)/Z)**(1/N)
    assert sn(K-B)<=eps+1e-14
    assert 0<=1-np.trace(p(B,N))/Z<=N*eps+1e-14
    assert np.linalg.norm(X-U)<=2*L*eps+1e-14
    assert np.linalg.norm(Y-V)<=4*L*eps+1e-14
    assert abs(np.sum(Y*I_center(K,H,L,u+d,Z))-np.sum(X*X))<1e-13
    floor=max(0,np.linalg.norm(V)-4*L*eps)**2/(np.linalg.norm(U)+2*L*eps)**2
    ratio=np.sum(Y*Y)/np.sum(X*X)
    assert 0<=floor<=ratio+1e-12
    assert (floor>0)==(beta!=32)
    return np.array([sn(K-B),eps,floor,ratio])

def I_center(K,H,L,c,Z):
    return np.linalg.matrix_power(K,c)@H@np.linalg.matrix_power(K,L-c)/sqrt(Z)

for beta,cut in [(4,6),(8,9),(16,13),(32,18)]:
    a=square(beta,48,cut)
    b=square(beta,80,cut)
    assert np.max(abs(a-b))<1e-10
    print(beta,cut,b,flush=True)
# Bound for the entropy of connected sets on a graph of degree 10.
for beta in range(1,1001):
    assert 100*cost(beta,6*sqrt(beta))<0.5
print('PASS: 8 noncommuting square tests, 1000 connected-set controls')

# Retained marked Schur return, including the eigenvector metric.
rng=np.random.default_rng(173)
for _ in range(128):
    S=rng.standard_normal((7,10))
    S/=np.linalg.norm(S,2)
    eta=1/5000
    S[4:]*=sqrt(eta)
    G=S@S.T
    H=rng.standard_normal((10,10))
    H=(H+H.T)/2
    B=S@H@S.T
    F=np.linalg.norm(H,2)
    z,U=np.linalg.eigh(G)
    d=z[-2]
    assert d>eta
    def lift(v):
        return np.vstack((np.eye(4),np.linalg.solve(v*np.eye(3)-G[4:,4:],G[4:,:4])))
    L,R=lift(z[-1]),lift(d)
    a,b=U[:4,-1],U[:4,-2]
    assert np.linalg.norm(L@a-U[:,-1])+np.linalg.norm(R@b-U[:,-2])<1e-11
    T=L.T@B@R
    assert abs(a@T@b-U[:,-1]@B@U[:,-2])<1e-11
    assert np.linalg.norm(T-B[:4,:4],2)<=F*(2*eta/(d-eta)+(eta/(d-eta))**2)
    assert np.linalg.norm(T-L.T@B@L,2)<=F*(z[-1]-d)*eta*d/(d-eta)**3
print('PASS: 128 two-energy marked Schur controls')

if __name__=='__main__' and '--plot' in __import__('sys').argv:
    import matplotlib.pyplot as plt
    from pathlib import Path
    fig,ax=plt.subplots(1,2,figsize=(10,3.6),layout='constrained')
    for beta in [1,4,32,256]:
        r=np.linspace(2,7)
        ax[0].semilogy(r,[100*cost(beta,x*sqrt(beta)) for x in r],label=str(beta))
    ax[0].axhline(1,color='black',ls=':')
    ax[0].axvline(6,color='grey',ls='--')
    ax[0].legend(title='β',ncol=2)
    ax[0].set(xlabel='Mean threshold / √β',ylabel='100 q(s)',title='Connected set cost after counting walks')
    for i,(beta,j) in enumerate([(4,6),(8,9),(16,13),(32,18)]):
        _,_,f,r=square(beta,80,j)
        ax[1].scatter(i,r,color='navy',label='Measured' if i==0 else None)
        ax[1].scatter(i,f,color='darkorange',marker='s',label='Lower estimate' if i==0 else None)
    ax[1].set_yscale('symlog',linthresh=1)
    ax[1].set_xticks(range(4),['4 / 6','8 / 9','16 / 13','32 / 18'])
    ax[1].set(xlabel='β / first discarded label',ylabel='E/D',title='SU(2) square, fixed pads and clock')
    ax[1].legend(loc='lower left',bbox_to_anchor=(0.24,0.015))
    plt.rcParams['svg.hashsalt']='tg173'
    fig.savefig(Path(__file__).resolve().parents[1]/'Artifacts/ym-terminal-frontier/TG173.svg',metadata={'Date':None})
    fig.savefig('/tmp/173.png')
