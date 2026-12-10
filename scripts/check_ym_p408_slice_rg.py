"""Complete odd-slice RG: algebra and finite quadrature, not a mass-gap test."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import importlib.util
import numpy as np
from scipy.special import logsumexp

p=Path(__file__).with_name('check_ym_p408_full_spatial_bidi.py')
if not p.exists():p=Path(__file__).with_name('ym_bidi_spatial_score.py')
spec=importlib.util.spec_from_file_location('wilson',p);w=importlib.util.module_from_spec(spec);spec.loader.exec_module(w)
rng=np.random.default_rng(369)

def scalar():
    n=0
    for i,j in product(range(65),range(-64,65)):
        r,b=F(i,64),F(j,64)
        T=2*(1-r);D=2*(1-r*b);C=1-r*r
        assert 0<=T<=D;assert 0<=1-b<=D
        assert T*(1-b)<=min(D*D,2*D)
        assert T-C==(1-r)**2<=D*D/4
        n+=4
    return n

def incidence():
    n=0;L=(4,4,4,6)
    for _ in range(8):
        U=w.rand((4,)+L);g=w.rand(L)
        # Gauge at odd time: g_{t+1}=original T_t for t even; even frames unchanged.
        g[:,:,:,::2]=[1,0,0,0];g[:,:,:,1::2]=U[3][:,:,:,::2]
        V=np.stack([w.mul(w.mul(g,U[i]),w.cj(w.sh(g,i))) for i in range(4)])
        assert np.allclose(V[3][:,:,:,::2],[1,0,0,0],atol=2e-14);n+=1
        H=w.mul(U[3][:,:,:,::2],U[3][:,:,:,1::2])
        assert np.allclose(V[3][:,:,:,1::2],H,atol=2e-14);n+=1
        for i in range(3):
            left=V[i][:,:,:,::2];mid=V[i][:,:,:,1::2];right=w.sh(left,3)
            transported=w.mul(w.mul(H,right),w.cj(w.sh(H,i)))
            P0=w.plaq(U,i,3)[:,:,:,::2];P1=w.plaq(U,i,3)[:,:,:,1::2]
            assert np.max(abs(P0-(left*mid).sum(axis=-1)))<2e-14;n+=P0.size
            assert np.max(abs(P1-(transported*mid).sum(axis=-1)))<2e-14;n+=P1.size
        for i,j in ((0,1),(0,2),(1,2)):
            assert np.max(abs(w.plaq(U,i,j)-w.plaq(V,i,j)))<2e-14;n+=np.prod(L)
    return n

def coarse_moments():
    n=0;L=(4,4,4,6)
    for _ in range(8):
        U=w.rand((4,)+L);g=w.rand(L)
        g[:,:,:,::2]=[1,0,0,0];g[:,:,:,1::2]=U[3][:,:,:,::2]
        V=np.stack([w.mul(w.mul(g,U[i]),w.cj(w.sh(g,i))) for i in range(4)])
        H=V[3][:,:,:,1::2];left=V[:3,:,:,:,::2];M=[];loss=[]
        for i in range(3):
            u=left[i];v=w.mul(w.mul(H,w.sh(u,3)),w.cj(w.sh(H,i)));r=np.linalg.norm(u+v,axis=-1)/2
            m=u.copy();mask=r>1e-14;m[mask]=(u+v)[mask]/(2*r[mask,None]);r[~mask]=0
            fine=2-w.plaq(U,i,3)[:,:,:,::2]-w.plaq(U,i,3)[:,:,:,1::2]
            assert np.all((1-(u*v).sum(axis=-1))/2<=fine+1e-14);n+=fine.size
            assert np.all(2*(1-r)<=fine+1e-14);n+=fine.size
            assert np.all(1-(m*u).sum(axis=-1)<=fine/2+1e-14);n+=fine.size
            M.append(m);loss.append(fine)
        M=np.array(M)
        for i,j in ((0,1),(0,2),(1,2)):
            fine=loss[i]+w.sh(loss[j],i)+w.sh(loss[i],j)+loss[j]
            assert np.all(1-w.plaq(M,i,j)<=5*(1-w.plaq(left,i,j)+fine/2)+1e-14);n+=fine.size
    return n



def quadrature():
    # Two adjacent spatial squares sharing edge 1. Finite product nodes, not certified Haar.
    N=7;idx=np.array(list(product(range(4),repeat=N)));nodes=w.rand((N,4))
    X=nodes[np.arange(N)[None,:],idx]
    A=w.mul(w.mul(w.mul(X[:,0],X[:,1]),w.cj(X[:,2])),w.cj(X[:,3]))[:,0]
    A+=w.mul(w.mul(w.mul(X[:,4],X[:,5]),w.cj(X[:,6])),w.cj(X[:,1]))[:,0]
    n=0;maxerr=0.
    for beta in (.5,2.3,8.,20.):
        for s in (0.,beta/2,beta):
            for trial in range(8):
                U=w.rand((N,));V=w.rand((N,));V[0]=-U[0];V[1]=U[1]
                r=np.linalg.norm(U+V,axis=-1)/2;M=U.copy();mask=r>1e-14;M[mask]=(U+V)[mask]/(2*r[mask,None]);r[~mask]=0
                Y=np.einsum('sij,ij->si',X,M);S=s*A+2*beta*(Y@r);z=logsumexp(S);prob=np.exp(S-z);b=prob@Y
                D=2*beta*(1-r*b);T=2*beta*(1-r);C=beta*(1-r*r)
                # All subsets of two chosen links, plus full alignment and alternating subset.
                for ids in ([0],[1],[2],[0,2],list(range(N)),[0,2,4,6]):
                    h=np.zeros(N);h[ids]=1-r[ids];K=logsumexp(S+2*beta*(Y@h))-z
                    R=T[ids].sum()-K;bound=np.dot(T[ids],1-b[ids])
                    assert R>=-1e-10 and R<=bound+1e-10;n+=2
                    assert bound<=np.minimum(D[ids]**2/beta,2*D[ids]).sum()+1e-10;n+=1
                    assert abs(K-C[ids].sum())<=np.minimum(D[ids]**2/beta,2*D[ids]).sum()+1e-10;n+=1
                    maxerr=max(maxerr,abs(K-C[ids].sum()))
                # Exact relative field, including the antipodal link.
                assert np.max(abs(X@np.array([1.,0,0,0])-X[:,:,0]))<1e-14;n+=1
                assert np.max(abs(np.einsum('sij,ij->si',X,U+V)-2*Y*r))<1e-14;n+=1
    return n,maxerr

if __name__=='__main__':
    print('PASS exact rational midpoint inequalities:',scalar())
    print('PASS original quaternion gauge/incidence comparisons:',incidence())
    print('PASS coarse kinetic and midpoint plaquette comparisons:',coarse_moments())
    n,e=quadrature();print('PASS finite interacting two-square quadrature assertions:',n);print('maximum absolute kinetic discrepancy (not an error bound):',e)
