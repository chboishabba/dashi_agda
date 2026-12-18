"""BR312 varying conformal ADM Maxwell Hamiltonian and SBP/SAT.

Manufactured mode standalone. Original mode requires BR290 Hopf magnetic
initializer; the electric perturbation is independently declared.
No coupled Einstein-RMHD, gravitational boundary or PDE theorem.
"""
import argparse
import numpy as np

def sbp(n,dx):
    D=np.zeros((n,n));D[0,:2]=(-1/dx,1/dx)
    D[-1,-2:]=(-1/dx,1/dx)
    for i in range(1,n-1):D[i,i-1]=-1/(2*dx);D[i,i+1]=1/(2*dx)
    h=np.full(n,dx);h[0]=h[-1]=dx/2
    bd=np.diag([-1]+[0]*(n-2)+[1])
    assert np.max(abs(h[:,None]*D+D.T*h[None,:]-bd))<1e-12
    return D,h

def derivative(v,D,axis):
    return np.moveaxis(np.tensordot(D,np.moveaxis(v,axis,0),axes=(1,0)),0,axis)

def curl(v,D):
    return np.stack([derivative(v[...,2],D,1)-derivative(v[...,1],D,2),
                     derivative(v[...,0],D,2)-derivative(v[...,2],D,0),
                     derivative(v[...,1],D,0)-derivative(v[...,0],D,1)],axis=-1)

def setup(n,mode):
    x=np.linspace(-1.5,1.5,n);dx=x[1]-x[0]
    X=np.stack(np.meshgrid(x,x,x,indexing='ij'),axis=-1)
    D,h=sbp(n,dx)
    if mode=='original':
        from check_hopf369_br290_magnetic_curl import initial
        import check_hopf369_br283_284_g4_coupled as owner
        g,v,U,orig_dx=initial(n)
        assert abs(dx-orig_dx)<1e-14
        gamma=g[...,1:,1:];psi=gamma[...,0,0]**.25
        assert np.max(abs(gamma-psi[...,None,None]**4*np.eye(3)))<1e-10
        assert np.max(abs(g[...,0,1:]))<1e-10
        assert np.max(abs(g[...,0,0]+1))<1e-10
        B_original=U[...,4:].copy()
        z0,z1,z2=np.moveaxis(X,-1,0);rr=1+np.sum(X*X,axis=-1)
        A=2*owner.src.EPS*np.stack([2*z0*z2-2*z1,2*z0+2*z1*z2,1-z0*z0-z1*z1+z2*z2],axis=-1)/rr[...,None]**2
        B=curl(A,D)
        correction=np.max(abs(B-B_original))
        assert np.isfinite(correction)
        print('BR312 original Hopf potential SBP recurl: signed source maximum correction',correction,flush=True)
        A=np.stack([X[...,1]*X[...,2],X[...,0]*X[...,1],X[...,0]*X[...,2]],axis=-1)*.1
        Esource=curl(A,D)  # separate probe, not original RMHD E
    else:
        r2=np.sum(X**2,axis=-1)
        psi=1+.07/(1+r2)+.02*X[...,0]*X[...,1]/(1+r2)
        A=np.stack([X[...,1]*X[...,2]/(1+r2),
                    X[...,0]*X[...,2]/(2+r2),
                    X[...,0]*X[...,1]/(1+r2)],axis=-1)
        B=curl(A,D)
        AE=np.stack([X[...,0]*X[...,1]/(1+r2),
                     X[...,1]*X[...,2]/(1+r2),
                     X[...,0]*X[...,2]/(1+r2)],axis=-1)
        Esource=curl(AE,D)
    k=psi**-2
    assert np.min(k)>0 and np.ptp(k)>(1e-12 if mode=='original' else 1e-5)
    assert np.max(abs(sum(derivative(B[...,i],D,i) for i in range(3))))<1e-12
    W=np.multiply.outer(np.multiply.outer(h,h),h)
    return D,h,k,W,Esource,B

def energy(k,W,E,B):
    return np.sum(W*k*np.sum(E*E+B*B,axis=-1))/2

def power(k,W,E,B,DE,DB):
    return np.sum(W[...,None]*k[...,None]*(E*DE+B*DB))

def boundary(k,h,E,B):
    satE=np.zeros_like(E);satB=np.zeros_like(B);incoming=outgoing=flux=0.
    for axis in range(3):
        wh=np.multiply.outer(*[h for j in range(3) if j!=axis])
        for side,sign in ((0,-1),(-1,1)):
            ix=[slice(None)]*3;ix[axis]=side;ix=tuple(ix)
            normal=np.zeros(3);normal[axis]=sign
            ee=E[ix];bb=B[ix];kk=k[ix]
            win=ee+np.cross(normal,bb)
            wout=ee-np.cross(normal,bb)
            flux+=np.sum(wh*kk**2*np.einsum('...i,...i->...',np.cross(ee,bb),normal))
            incoming+=np.sum(wh*kk**2*np.sum(win*win,axis=-1))/4
            outgoing+=np.sum(wh*kk**2*np.sum(wout*wout,axis=-1))/4
            satE[ix]-=kk[...,None]*win/(2*h[side])
            satB[ix]+=kk[...,None]*np.cross(normal,win)/(2*h[side])
    return flux,incoming,outgoing,satE,satB

def rhs(D,h,k,E,B):
    # Variation of BR273 with h=psi^4 I and unit lapse, zero shift.
    de=curl(k[...,None]*B,D)
    db=-curl(k[...,None]*E,D)
    flux,inc,out,se,sb=boundary(k,h,E,B)
    return de+se,db+sb,flux,inc,out,de,db

def run(n,mode):
    D,h,k,W,E,B=setup(n,mode)
    de,db,flux,inc,out,rawde,rawdb=rhs(D,h,k,E,B)
    raw=power(k,W,E,B,rawde,rawdb)
    sat=power(k,W,E,B,de,db)
    wrong=power(k,W,E,B,2*rawde-de,2*rawdb-db)
    omitted=max(np.max(abs(rawde-k[...,None]*curl(B,D))),
                np.max(abs(rawdb+k[...,None]*curl(E,D))))
    assert np.isfinite(omitted) and omitted>0
    assert abs(raw+flux)<2e-10 and abs(flux-(out-inc))<2e-10
    assert abs(sat+inc+out)<2e-10 and sat<=1e-12
    assert wrong>sat and inc>0
    print('BR312',mode,n,'k_span',np.ptp(k),
          'divB',np.max(abs(sum(derivative(B[...,i],D,i) for i in range(3)))),flush=True)
    print('BR312 raw_flux',raw,flux,'SAT',sat,'target',-inc-out,
          'wrong_penalty',wrong,'omitted_grad_k',omitted,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=7)
    p.add_argument('--mode',choices=('manufactured','original'),default='manufactured')
    a=p.parse_args();run(a.n,a.mode)
