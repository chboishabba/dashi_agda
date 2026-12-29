"""TG179. Closed tile incidence, raw electric characters, signed visits.
Original Wilson DOI 10.1103/PhysRevD.10.2445. Reuse TG173 EC5 square.
Small controls only. No continuous full lattice quadrature certificate.
"""
from itertools import product,combinations
from collections import Counter
import numpy as np
import sympy as sp
from scipy.special import ive
from check_ym_p408_positive_transfer import fuse_with_weight

def tiles(N):
    # time, link, peel, spare. Reflection of the half cube inside each tile.
    miss,other=Counter(),Counter()
    def face(x,i,j):
        return (tuple(t%n for t,n in zip(x,N)),i,j)
    for a,b,c,d in product(range(N[0]),range(N[1]),range(N[2]//2),range(N[3]//2)):
        x=[a,b,2*c+1,2*d+1]
        miss[face(x,0,1)]+=1
        x[2]+=(-1)**c
        other[face(x,0,1)]+=1
        x[2]=min(x[2],2*c+1)
        for i,j in [(0,1),(1,0)]:
            for inc in (0,1):
                y=x.copy()
                y[i]+=inc
                other[face(y,j,2)]+=1
    assert set(miss).isdisjoint(other)
    assert max(miss.values())==1 and max(other.values())<=2
    assert len(miss)*4==np.prod(N)
    assert sum(other.values())==5*len(miss)
    return len(miss)
print('checkpoint: reflected tiles',sum(tiles(N) for N in product([4,6,10],[4,6],[4,8,12],[4,8])),flush=True)
# Exact noncommuting route expansion for two labels at three successive rows.
# Each raw row is a Gram and all outcomes sum to the original K.
def visits():
    labels=list(product(range(3),repeat=2))
    T={v:sp.Matrix([1,v[0]-v[1],1-v[1]]) for v in labels}
    A={v:t*t.T for v,t in T.items()}
    assert any(a*b!=b*a for a,b in combinations(A.values(),2))
    zero=sp.zeros(3)
    K=sum(A.values(),zero)
    U=zero
    for mask in product([0,1],repeat=2):
        R=sum((A[v] for v in labels if all(not b or x!=0 for x,b in zip(v,mask))),zero)
        U=U+(-1)**sum(mask)*R**3
    V=zero
    neg=0
    for i,j,k in product(labels,repeat=3):
        term=A[i]*A[j]*A[k]
        neg+=int(bool(term.trace()<0))
        if all(0 in col for col in zip(i,j,k)):
            V=V+term
    assert U==V and neg>0
    assert (K**3-U)!=zero
    return neg
print('checkpoint: exact paths 729, negative traces',visits(),flush=True)

def square(beta,n,r=3):
    # Raw torus rotation by 2pi/r, sandwiched by site Haar projections.
    b=[2*(j+1)*ive(j+1,beta/2)/(beta/2) for j in range(2*n)]
    M=np.array([[float(fuse_with_weight(i,j,b)) for j in range(n)] for i in range(n)])
    e=(ive(np.arange(1,n+1),beta)/ive(1,beta))**4
    K=(M*e)@M.T
    scale=np.linalg.eigvalsh(K)[-1]
    K/=scale
    frac=np.array([[sum(k%r==a for k in range(-j,j+1,2))/(j+1) for j in range(n)] for a in range(r)])
    assert np.allclose(frac.sum(axis=0),1)
    S=np.vstack([np.sqrt(f*e/scale)[:,None]*M.T for f in frac])
    assert np.linalg.norm(K-S.T@S)<1e-12
    R=S[n:].T@S[n:]
    assert np.linalg.norm(K@R-R@K)>1e-9
    p=np.linalg.matrix_power
    m=5
    L=3*m
    N=2*L
    Z=np.trace(p(K,N))
    q=(np.trace(p(R,N))/Z)**(1/N)
    U=p(K,m)-p(R,m)
    err=np.linalg.norm(p(K,L)-p(U,3))/np.sqrt(Z)
    assert err<=np.expm1(3*np.log1p(q**m))+1e-13
    H=(np.eye(n,k=1)+np.eye(n,k=-1))/2
    def pair(use):
        def row(k):
            return p(U,k//m)@p(K,k%m) if use else p(K,k)
        def I(k):return row(k)@H@row(L-k).T/np.sqrt(Z)
        return I(6)-I(8),I(5)-2*I(7)+I(9)
    x,y=pair(False)
    X,Y=pair(True)
    assert np.linalg.norm(x-X)<=2*((1+q**m)**3-1)
    assert np.linalg.norm(y-Y)<=4*((1+q**m)**3-1)
    return q,err,np.linalg.norm(x-X),np.linalg.norm(y-Y)
data=[]
for beta in [2,4,8,16,32]:
    a=np.array(square(beta,48))
    b=np.array(square(beta,80))
    assert max(abs(a-b))<1e-10
    data.append(a)
    print(beta,a)
print('checkpoint: 10 square truncations',flush=True)
# Spectral moment bounds including a two-sided normalized mark.
rng=np.random.default_rng(178)
for trial in range(180):
    n=16
    z=np.geomspace(1,1e-12,n)
    V=np.linalg.qr(rng.normal(size=(n,n)))[0]
    G=(V*z)@V.T
    c,W=np.linalg.eigh(G[:5,:5])
    Y=W.T@V[:5,:]
    d=.85
    T=Y*(c[:,None]>=d*z[None,:])
    N=12
    h=2
    rhs=(c**N).sum()/d**N
    assert ((T**2)@(z**N)).sum()<=rhs+1e-13
    assert ((T**2)@(z**(N-1))*c).sum()<=d*rhs+1e-13
    assert ((T**2)@(z**(N-2))*c**2).sum()<=d*d*rhs+1e-13
print('PASS: 540 thermal moment bounds')

# Direct padded power lifts. A near coincidence c/z=1 is allowed.
def lifts():
    for _ in range(120):
        V=np.linalg.qr(rng.normal(size=(10,10)))[0]
        z=np.exp(rng.uniform(-3,0,10))
        G=(V*z)@V.T
        D=np.diag(z)
        C=G[:4,:4]
        Y=V[:4,:]
        X=V[4:,:]
        J=G[:4,4:]
        m=3
        p=np.linalg.matrix_power
        N=24
        Z=sum(z**N)
        q=(np.trace(p(C,N))/Z)**(1/N)
        Ym=sum(p(C,k)@J@X@p(D,-k-1) for k in range(m))
        assert np.linalg.norm(Y-Ym-p(C,m)@Y@p(D,-m))<1e-10
        root=(V*np.sqrt(z))@V.T
        H=rng.normal(size=(10,10))
        H=(H+H.T)/2
        H/=np.linalg.norm(H,2)
        L=root@np.vstack((Ym,X))/np.sqrt(z)
        for a in [4,6,8]:
            c=N//2-a
            U=p(D,a)@(V.T@H@V-L.T@H@L)@p(D,c)
            assert np.linalg.norm(U)/np.sqrt(Z)<=2*q**(m+.5)+q**(2*m+1)+1e-12
lifts()
print('PASS: 120 lift identities and 360 unequal/equal pad checks')

if '--plot' in __import__('sys').argv:
    import matplotlib.pyplot as plt
    from pathlib import Path
    fig,(ax,bx)=plt.subplots(1,2,figsize=(10,3.4),layout='constrained')
    for pos in range(4):
        ax.axvspan(2*pos,2*pos+2,color=['#e4eff6','#f6f1e7'][pos%2])
        center=2*pos+1
        for row in range(3):
            ax.plot([center,center+(-1)**pos],[row,row],lw=2,color='#526073')
            ax.scatter(center,row,c='#b04824',s=62,zorder=3,marker='s')
            ax.scatter((center+(-1)**pos)%8,row,c='#00557d',s=34,zorder=3)
    ax.set(xlim=(-.3,8.3),ylim=(-.6,2.6),yticks=[],xlabel='Peeling axis • red target, blue opposite face',
           title='Reflected cubes share at most two copies')
    for i,(q,*_) in enumerate(data):
        m=np.arange(1,51)
        bx.semilogy(m,q**m,label='β = '+str(2**(i+1)))
    bx.set(ylim=(1e-10,1.1),xlabel='Consecutive omitted rows',ylabel='Relative bound',title='One-square C₃ no-visit cost')
    bx.legend(ncol=2,fontsize=8)
    plt.rcParams['svg.hashsalt']='tg179'
    fig.savefig(Path(__file__).resolve().parents[1]/'Artifacts/ym-terminal-frontier/TG179.svg',metadata={'Date':None})
    fig.savefig('/tmp/tg179.png')
# Grouped Fourier coefficients for two disjoint patches. The empty support
# and both one-sided returns must cancel in the centered product.
for r in (2,3,4,5):
    for l in range(1,4):
        for h in range(1,4):
            t=sp.Symbol('t')
            u=(1+t)**l-1
            v=(1+t)**h-1
            assert sp.expand((1+t)**(l+h)-(1+t)**l-(1+t)**h+1-u*v)==0
            p=sp.Rational(1,r**l)
            q=sp.Rational(1,r**h)
            for a,b in product([0,1],repeat=2):
                assert (a-p)*(b-q)==a*b-p*b-q*a+p*q
            # Fully refreshed auxiliary register with an unchanged slow pair.
            k=sp.Matrix([[19,1],[1,19]])/20
            R=(1-p)*k
            A=p*k
            assert sum((R**j*A*k**(4-j) for j in range(5)),sp.zeros(2))==(1-(1-p)**5)*k**5
print('PASS: 36 two-patch Fourier and slow-register controls')
