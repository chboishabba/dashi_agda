"""TG164. Symbolic normalization, real Wilson-type bridge quadrature and sharpness.
See Docs/physics/YMClayP408WallFrequency20261214.md for sources and scopes.
"""
import numpy as np
import sympy as s
from scipy.special import ive
from math import log, log1p, sqrt
import sys

x,y=s.symbols('x y',real=True)
g,k=[s.Function(z)(x,y) for z in ('g','k')]
a,b=k.diff(x)/k,k.diff(y)/k
flux=((g*g*b).diff(x)+(g*g*a).diff(y))/2
assert s.simplify(k*g*(g/k).diff(x,y)-g*g.diff(x,y)-a*b*g*g+flux)==0
# Mixed log derivative cancels only after integration of BOTH first terms.
print('quotient flux PASS',flush=True)

def avg(a):
    return np.mean(a)
def checkclose(a,b):
    np.testing.assert_allclose(a,b,atol=3e-11,rtol=2e-9)
def bridge(beta,u,v,N=64):
    # Positive integral transfer exp(beta*cos(x-y)), two endpoint score cuts.
    t=2*np.pi*np.arange(N)/N
    d=t[:,None]-t[None,:]
    K=np.exp(beta*(np.cos(d)-1))/N
    K/=K[0].sum()
    X=-beta*np.sin(d)*K
    Y=-X
    XY=(beta*np.cos(d)-beta**2*np.sin(d)**2)*K
    power=lambda n:np.linalg.matrix_power(K,n)
    H=np.diag(np.cos(t)+.37*np.sin(2*t))
    L=u+4+v
    Z=np.trace(power(2*L))
    A=power(L)
    Ax=X@power(L-1)
    Ay=power(L-1)@Y
    Axy=X@power(L-2)@Y
    checkclose(Axy,XY@power(L-1))
    pi=A*A/Z
    checkclose(pi.sum(),1)
    for co in [(1,0,-2,0,1),(0,1,0,-1,0)]:
        # Wall positions 1 and L-1
        M=sum(c*power(u+i-1)@H@power(v+3-i) for i,c in enumerate(co))
        B=K@M@K
        Bx=X@M@K
        By=K@M@Y
        Bxy=X@M@Y
        m=B/A
        ax=Ax/A
        by=Ay/A
        mxy=(Bxy-Bx*by-By*ax-B*(Axy/A-2*ax*by))/A
        for i,j in [(0,0),(3,15),(19,7),(4,52)]:
            W=K[i,:,None]*power(L-2)*K[:,j]/A[i,j]
            alpha=X[i,:]/K[i,:]-ax[i,j]
            gamma=Y[:,j]/K[:,j]-by[i,j]
            checkclose((W*(M/power(L-2)-m[i,j])*alpha[:,None]*gamma).sum(),mxy[i,j])
        checkclose((pi*m*mxy).sum(),((ax*by*B**2-Bx*By).sum())/Z)
        checkclose((B*Bxy).sum(),-(Bx*By).sum())
        assert (pi*m*m).sum()>0
for beta in (.5,1.5,3):
    for u,v in [(2,2),(2,3),(4,2)]:
        bridge(beta,u,v)
print('18 signed bridge stencils PASS (numerical quadrature)',flush=True)

def frequency(n):
    # Normalize the two orthogonal packets to equal E. Work in logs.
    def packet(j):
        p,q=log(ive(n,1)),log(ive(n+j,1))
        d=q-p
        le=2*(2*p+2*q+4*p+2*log1p(-np.exp(2*d)))
        r=np.exp(-2*d)*(1-np.exp(2*d))**2
        return le,r
    e1,r1=packet(1)
    e2,r2=packet(2)
    assert e2<e1 and r2>r1
    # Derivative product per unit squared norm for U and V
    h1,h2=n*(n+1),-n*(n+2)
    U=(h1+h2)/2
    V=(h1*r2+h2*r1)/(r1+r2)
    assert abs(U-V)>.8*n*n
    L=1-e2
    return abs(U-V),L,(L/log(2+L))**2
ns=np.arange(2,121)
data=np.array([frequency(n) for n in ns])
assert np.isfinite(data).all()
print('119 log-domain signed packet controls PASS',flush=True)

if '--plot' in sys.argv:
    import matplotlib.pyplot as plt
    plt.rcParams.update({'svg.fonttype':'none','svg.hashsalt':'163'})
    fig,ax=plt.subplots(1,2,figsize=(9,3.4),layout='constrained')
    for line,name,c in zip((data[:,0],data[:,1],data[:,2]),
                           ('Signed derivative difference','Log cost L','(L / log(2 + L))²'),
                           ('#00766e','#a34018','#394674')):
        ax[0].loglog(ns,line,label=name,color=c,lw=2)
    ax[0].set(xlabel='Rotor frequency n',title='A   Two packets with equal E')
    ax[0].legend(frameon=False,fontsize=8)
    r=np.geomspace(1e-8,1,200)
    ax[1].loglog(r,r*(1+np.log(1/r))**2,color='#00766e',lw=2,label='Scaled upper envelope')
    ax[1].loglog(r,r,'--',color='#a34018',label='R')
    ax[1].set(xlabel='Physical ratio R = E / D',title='B   Small-ratio estimate')
    ax[1].legend(frameon=False)
    for a in ax:
        a.spines[['top','right']].set_visible(False)
    fig.savefig('Docs/physics/figures/YMWallFrequency.svg',metadata={'Date':None})
    fig.savefig('/tmp/w163.png',dpi=90)

# Scalar distribution splitting and noncommuting frequency/energy tests.
for B in [1,2,10,100,1e5]:
    for z in np.geomspace(1e-6,1e6,121):
        s0=B*z
        psi=s0*log1p(z)
        W=B*(1+psi)+((1+psi)/log(2+(1+psi)/B))**2
        assert s0**2<=10*W
        t=.05*log1p(z)
        assert B*t*t*np.exp(t) <= s0*t/2
rng=np.random.default_rng(164)
for beta in [1.,3.,7.]:
    B=1+beta
    size=32
    t=np.arange(size)*2*np.pi/size
    w=np.exp(.3*beta*(np.cos(t)-1))
    K=w[:,None]*np.exp(beta*(np.cos(t[:,None]-t[None,:])-1))*w[None,:]
    lam,U=np.linalg.eigh(K)
    lam/=lam[-1]
    use=lam>1e-12
    h=-np.log(lam[use])
    U=U[:,use]
    omega=np.fft.fftfreq(size)*size
    F=np.fft.fft(U,axis=0,norm="ortho")
    assert np.linalg.norm((F.conj().T@(omega[:,None]**2*F))*(h[:,None]-h[None,:]))>1
    for cutoff in [0,.1,.5,1,2,4,8,12,20]:
        v=rng.normal(size=len(h))
        low=h<=cutoff
        for freq in [1,3,7,10,14]:
            A=F[abs(omega)>freq]
            cost=np.linalg.norm(A*np.exp(-h),2)
            lhs=np.linalg.norm(A@v)**2
            rhs=2*(cost*np.exp(cutoff)*np.linalg.norm(v[low]))**2+2*np.linalg.norm(v[~low])**2
            assert lhs<=rhs+1e-10
print('605 scalar tail scales and 135 noncommuting spectral splits PASS')
