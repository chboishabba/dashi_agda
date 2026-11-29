"""BR329 all-six-face ADM stress/flux and moving conormal source inverse.
Uses BR283 equations on admissible manufactured RMHD states (full 16 packet).
Original Hopf dataset only via explicit --mode original and original BR283 code.
"""
import argparse
import numpy as np

def manufactured(n):
    x=np.linspace(-1,1,n)
    X=np.stack(np.meshgrid(x,x,x,indexing='ij'),axis=-1)
    psi=1+.06/(1+np.sum(X**2,axis=-1))
    h=psi[...,None,None]**4*np.eye(3)
    h[...,0,1]=h[...,1,0]=.012*X[...,2]
    h[...,1,2]=h[...,2,1]=.007*X[...,0]
    beta=np.stack([.04+.01*X[...,1],-.025+.007*X[...,2],.016-.009*X[...,0]],axis=-1)
    alpha=1.05+.015/(1+np.sum(X**2,axis=-1))
    g=np.zeros((n,n,n,4,4));g[...,1:,1:]=h
    g[...,0,1:]=g[...,1:,0]=np.einsum('...ij,...j->...i',h,beta)
    g[...,0,0]=-alpha**2+np.einsum('...i,...ij,...j->...',beta,h,beta)
    rho=1.3+.02*X[...,2]
    j=np.stack([.08+.01*X[...,0],-.07+.015*X[...,1],.055+.006*X[...,2]],axis=-1)
    S=np.zeros(h.shape)
    S[...,0,0]=.32+.01*X[...,0];S[...,1,1]=.43+.01*X[...,1];S[...,2,2]=.51+.01*X[...,2]
    S[...,0,1]=S[...,1,0]=.02;S[...,0,2]=S[...,2,0]=-.016;S[...,1,2]=S[...,2,1]=.013
    normal=np.zeros(g.shape[:-1]);normal[...,0]=-alpha
    Q=np.zeros((n,n,n,3,4));Q[...,0]=beta;Q[...,1:]=np.eye(3)
    jc=np.einsum('...ia,...i->...a',Q,j)
    T=rho[...,None,None]*normal[..., :,None]*normal[...,None,:]
    T+=normal[..., :,None]*jc[...,None,:]+jc[..., :,None]*normal[...,None,:]
    T+=np.einsum('...ia,...ij,...jb->...ab',Q,S,Q)
    den=alpha*np.sqrt(np.linalg.det(h))
    source=den[...,None,None]*(np.linalg.inv(g)@T)
    return g,source,den,(rho,j,S),X

def original(n):
    import check_hopf369_br283_284_g4_coupled as d
    g,v,U,dx=d.initial(n)
    T,up,F,den,margin=d.matter(g,U)
    assert margin>0
    packet=np.concatenate([U[...,:4][...,None,:],F[...,:,:4]],axis=-2)
    X=np.stack(np.meshgrid(np.linspace(-1.5,1.5,n),repeat=3,indexing='ij'),axis=-1)
    return g,packet,den,None,X

def run(n,mode):
    g,A,den,local,X=(manufactured(n) if mode=='manufactured' else original(n))
    restored=g@(A/den[...,None,None]);asym=np.max(abs(restored-np.swapaxes(restored,-1,-2)))
    assert asym<2e-9
    I=np.linalg.inv(g);source=den[...,None,None]*(I@restored)
    inv_err=np.max(abs(source-A));assert inv_err<2e-9
    h=g[...,1:,1:];beta=np.linalg.solve(h,g[...,0,1:][...,None])[...,0];alpha=np.sqrt(np.einsum('...i,...i->...',beta,g[...,0,1:])-g[...,0,0]);root=np.sqrt(np.linalg.det(h))
    rho=(-A[...,0,0]/root+np.einsum('...i,...i->...',beta,A[...,0,1:]/root[...,None]))/alpha
    assert np.all(rho>0)
    # Full momentum cannot be inferred by matching energy scalar.
    normals=[];max_move=0.;max_sign=0.;min_spacelike=1e9;max_flux=0.
    for axis in range(3):
        for side,sgn in ((0,-1.),(-1,1.)):
            sl=[slice(None)]*3;sl[axis]=side;sl=tuple(sl)
            xi=np.zeros(A[sl].shape[:-1]);xi[...,axis+1]=sgn
            speed=.06*(1+.2*np.tanh(X[sl][..., (axis+1)%3]))
            xi[...,0]=-speed
            # Oriented full four-component conormal current, moving wall:
            # -speed * U_nu + sign * F^axis_nu, no material fitting.
            flux=np.einsum('...m,...mn->...n',xi,A[sl])
            expected=sgn*A[sl][...,axis+1,:]-speed[...,None]*A[sl][...,0,:]
            err=np.max(abs(flux-expected));assert err<1e-12
            stationary=sgn*A[sl][...,axis+1,:]
            max_move=max(max_move,np.max(abs(flux-stationary)))
            q=np.einsum('...m,...mn,...n->...',xi,I[sl],xi)
            min_spacelike=min(min_spacelike,np.min(q));assert np.min(q)>0
            unit=xi/np.sqrt(q)[...,None]
            normalized=np.einsum('...m,...mn->...n',unit,A[sl])
            assert np.max(abs(normalized-flux/np.sqrt(q)[...,None]))<1e-12
            wrong=sgn*A[sl][...,axis+1,:]+speed[...,None]*A[sl][...,0,:]
            max_sign=max(max_sign,np.max(abs(wrong-flux)))
            max_flux=max(max_flux,np.max(abs(flux)))
            # Conservation of covector momentum requires all 4 components.
            assert np.max(abs(flux[...,1:]))>1e-4
            normals.append((axis,side,np.max(abs(flux)),np.min(q)))
    assert max_move>1e-3 and max_sign>max_move and min_spacelike>0
    print('BR329',mode,n,'full 16-to-10 stress inverse',inv_err,'metric antisymmetry',asym,'positive rho',float(rho.min()),
          'six faces',len(normals),'moving work change',max_move,'wrong conormal sign',max_sign,
          'minimum spacelike normal norm',min_spacelike,'largest four-current',max_flux,flush=True)
    print('BR329 HELD actual relative boundary-to-harmonic trace, external reservoir stress and causal exterior',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=5)
    p.add_argument('--mode',choices=('manufactured','original'),default='manufactured')
    a=p.parse_args();run(a.n,a.mode)
