"""Original SU2 periodic Wilson three-copy slice orbit, exact phase structure.
Numerical finite configurations, not an equilibrium ensemble or mass-gap test.
"""
import itertools as it
import numpy as np
from collections import Counter

OMEGA=np.exp(2j*np.pi/3)
CH=np.array([[OMEGA**(-k*r) for r in range(3)] for k in range(3)])/3

def mul(a,b):
    av,bv=a[...,1:],b[...,1:]
    return np.concatenate([(a[...,0]*b[...,0]-np.sum(av*bv,axis=-1))[...,None],a[...,0,None]*bv+b[...,0,None]*av+np.cross(av,bv)],axis=-1)

def conj(a):return a*np.array([1.,-1.,-1.,-1.])
def expq(x):
    n=np.linalg.norm(x,axis=-1)
    return np.concatenate([np.cos(n)[...,None],np.sinc(n/np.pi)[...,None]*x],axis=-1)

def identity(shape):
    x=np.zeros((*shape,4));x[...,0]=1;return x

def ft(x):return np.einsum('kr,r...->k...',CH,x)

def plaquette(u,i,j):
    # u: replica,time,x,y,z,direction,quaternion
    a=u[...,i,:];b=u[...,j,:]
    return mul(mul(a,np.roll(b,-1,axis=1+i)),conj(mul(b,np.roll(a,-1,axis=1+j))))

def spatial(u):
    return sum((1-plaquette(u,i,j)[...,0]).sum(axis=(2,3,4)) for i,j in it.combinations(range(1,4),2))

def temporal(u):
    return sum((1-plaquette(u,0,j)[...,0]).sum(axis=(2,3,4)) for j in range(1,4))

def shift(u,ell):
    return np.stack([np.roll(u[:,t],-ell[t],axis=0) for t in range(u.shape[1])],axis=1)

def seam(u,beta):
    M=u.shape[1];c=np.zeros(M,complex);direct=np.zeros((M,3));point=[]
    for i in range(1,4):
        a=mul(mul(conj(u[...,0,:]),u[...,i,:]),np.roll(u[...,0,:],-1,axis=1+i));b=np.roll(u[...,i,:],-1,axis=1)
        ah,bh=ft(a),ft(b);v=np.sum(ah[1].conj()*bh[1],axis=-1);point.append(v);c+=v.sum(axis=(1,2,3))
        for d in range(3):direct[:,d]+=(1-np.sum(a*np.roll(b,-d,axis=0),axis=-1)).sum(axis=(0,2,3,4))*beta
    logw=6*beta*np.real(c[:,None]*OMEGA**np.arange(3)[None,:]);logw-=logw.max(axis=1,keepdims=True)
    w=np.exp(logw);w/=w.sum(axis=1,keepdims=True)
    return c,w,direct,point

def loop(w,charges):
    # Positive closure computed by cyclic convolution; numerator with signed phases.
    M=len(w);tail=np.cumsum(charges[::-1])[::-1]-charges
    assert sum(charges)%3==0
    den=np.array([1.,0.,0.]);num=den.astype(complex)
    for t in range(M):
        new=np.zeros(3);newn=np.zeros(3,complex)
        for d in range(3):
            new+=w[t,d]*np.roll(den,d);newn+=w[t,d]*OMEGA**((int(tail[t])*d)%3)*np.roll(num,d)
        den,num=new,newn
    assert den[0]>0
    return num[0]/den[0],den[0]

def fourier_loop(w,charges):
    M=len(w);tail=np.cumsum(charges[::-1])[::-1]-charges
    lam=w@np.array([[OMEGA**(k*d) for k in range(3)] for d in range(3)])
    d=np.prod(lam,axis=0).sum();n=sum(np.prod(lam[np.arange(M),(k+tail)%3]) for k in range(3))
    return n/d

def tree_gauge(u):
    v=u.copy();M,L=u.shape[1:3];g=identity(u.shape[:-2]);
    for x in it.product(range(L),repeat=3):
        if x==(0,0,0):continue
        i=max(j for j in range(3) if x[j]);parent=list(x);parent[i]-=1;parent=tuple(parent)
        g[(slice(None),slice(None),*x)]=mul(g[(slice(None),slice(None),*parent)],u[(slice(None),slice(None),*parent,i+1)])
    for i in range(4):v[...,i,:]=mul(mul(g,u[...,i,:]),conj(np.roll(g,-1,axis=1+i)))
    return v

def test(u,beta,rng,brute=True):
    M,L=u.shape[1:3];cnt=0;c,w,direct,points=seam(u,beta);p=np.exp(-(direct-direct.min(axis=1,keepdims=True)));p/=p.sum(axis=1,keepdims=True)
    assert np.max(abs(w-p))<1e-11;cnt+=1
    for _ in range(12):
        ell=rng.integers(0,3,M);v=shift(u,ell);actual=temporal(v).sum()*beta;expected=direct[np.arange(M),(np.roll(ell,-1)-ell)%3].sum()
        assert abs(actual-expected)<1e-9*max(1.,abs(actual));cnt+=1
        assert abs(spatial(v).sum()-spatial(u).sum())<1e-10;cnt+=1
    lam=w@np.array([OMEGA**d for d in range(3)]);d=6*np.sqrt(3)*beta*abs(c);e=np.exp(-d);cap=(1-e)/(1+2*e)
    assert np.all(abs(lam)<=cap+1e-12);cnt+=M
    # Actual same-slice deficit mark and complete spatial action score.
    F=spatial(u)/(3*L**3);A=3*L**3-spatial(u);zf=3*ft(F)[2];za=3*ft(A)[2]
    # Q=(1+q^2)D_j-q(D_{j-1}+D_{j+1}), D_j=C_j-2C_{j+1}+C_{j+2}.
    q=.8;j=M//4 if M>=8 else 2;coeff=Counter()
    for a,b in [(j,1+q*q),(j-1,-q),(j+1,-q)]:
        for z,k in enumerate((1,-2,1)):coeff[(a+z)%M]+=b*k
    assert 0 not in coeff;cnt+=1
    Q=0j;response=0j
    for t in range(M):
        for sep,b in coeff.items():
            v=(t+sep)%M;h=np.zeros(M,int);h[t]-=1;h[v]+=1;rr,den=loop(w,h);ff=fourier_loop(w,h)
            if den>1e-8:assert abs(rr-ff)<1e-7;cnt+=1
            Q+=b*zf[t]*zf[v].conj()*rr/(3*M)
            for s in range(M):
                h=np.zeros(M,int);h[t]-=1;h[v]-=1;h[s]-=1;rr,_=loop(w,h)
                response+=b*zf[t]*zf[v]*za[s]*rr/(3*M)
    if brute:
        den=0.;Q0=0j;R0=0j
        for ell0 in it.product(range(3),repeat=M-1):
            ell=np.array((0,*ell0));p=np.prod(w[np.arange(M),(np.roll(ell,-1)-ell)%3]);phase=OMEGA**(-ell);f=zf*phase;a=za*phase
            Q0+=p*sum(b*np.sum(f*np.roll(f.conj(),-sep)) for sep,b in coeff.items())/(3*M)
            R0+=p*sum(b*np.sum(f*np.roll(f,-sep)) for sep,b in coeff.items())*a.sum()/(3*M);den+=p
        assert abs(Q-Q0/den)<1e-8;cnt+=1
        assert abs(response-R0/den)<1e-8;cnt+=1
    print('M,L,beta',M,L,beta,'charge moduli',abs(lam).min(),abs(lam).max(),'Q orbit',Q,'signed response orbit',response,'checks',cnt,flush=True)
    return cnt

def special(beta=100.):
    # Three spatial groups with equal-magnitude seam charge and phases 0,+,-.
    M,L=6,3;u=identity((3,M,L,L,L,4));ang=np.array([-.12,0,.12]);v=expq(np.c_[ang,np.zeros((3,2))])
    u[:,0,...,1,:]=v[:,None,None,None,:]
    for x in range(L):u[:,1,x,:,:,1,:]=np.roll(v,-x,axis=0)[:,None,None,:]
    c,w,d,pts=seam(u,beta);local=pts[0][0];assert np.min(abs(local))>0;assert abs(c[0])<1e-13;assert np.max(abs(w[0]-1/3))<1e-12
    # Flat commuting holonomies: all original plaquettes flat but phase seam can lock.
    u=identity((3,M,L,L,L,4));u[...,1,:]=v[:,None,None,None,None,:];assert np.max(abs(spatial(u)))<1e-12 and np.max(abs(temporal(u)))<1e-12
    c,w,d,_=seam(u,beta*100);lam=w@np.array([OMEGA**d for d in range(3)]);assert np.min(abs(lam))>1-1e-12
    print('regular cancellation local charge min',np.min(abs(local)),'cancelled seam',np.max(abs(np.exp(2j*np.pi*np.arange(3)/3)@np.ones((3,1))/3)),'flat locked charge',np.min(abs(lam)),flush=True)
    return 5

if __name__=='__main__':
    rng=np.random.default_rng(369);n=0
    for M,L,beta in [(6,2,20.),(6,3,100.),(12,3,100.)]:
        u=expq(rng.normal(size=(3,M,L,L,L,4,3))*.25/np.sqrt(beta))
        n+=test(u,beta,rng,brute=M==6)
        v=tree_gauge(u);assert np.max(abs(spatial(u)-spatial(v)))<1e-10 and np.max(abs(temporal(u)-temporal(v)))<1e-10;n+=2
        n+=test(v,beta,rng,brute=M==6)
    # Four-leg neutral charge cube, 27=1+12+8+6 (support 0,2,3,4).
    hist=Counter(sum(k!=0 for k in a) for a in it.product((-1,0,1),repeat=4) if sum(a)%3==0)
    assert hist=={0:1,2:12,3:8,4:6};n+=1
    n+=special();print('PASS',n,'finite source/phase/whole-orbit comparisons; no ensemble or physical gap')
