"""BR315 anisotropic ADM Maxwell characteristic SAT from BR273 Hessian.
Zero shift and positive lapse, general SPD spatial metric, frozen coefficients.
Manufactured case standalone; original case uses BR312 Hopf geometry/B.
No gravitational, RMHD, constraint-preserving or continuum exterior claimed.
"""
import argparse
import numpy as np
import check_hopf369_br312_conformal_adm_sbp as em

def run(n,mode):
    D,h=em.sbp(n,3/(n-1))
    x=np.linspace(-1.5,1.5,n)
    X=np.stack(np.meshgrid(x,x,x,indexing='ij'),axis=-1)
    r2=np.sum(X**2,axis=-1)
    if mode=='original':
        DD,hh,k,WW,E,B=em.setup(n,'original')
        assert np.max(abs(D-DD))<1e-13
        assert np.max(abs(h-hh))<1e-13
        metric=k[...,None,None]**-2*np.eye(3)
        lapse=np.ones_like(k)
    else:
        metric=np.zeros(X.shape[:-1]+(3,3))
        metric[...,0,0]=1.2+.04*X[...,0]**2
        metric[...,1,1]=.8+.03*X[...,1]**2
        metric[...,2,2]=1.5+.02*X[...,2]**2
        metric[...,0,1]=metric[...,1,0]=.05*np.tanh(X[...,2])
        metric[...,1,2]=metric[...,2,1]=.03*np.tanh(X[...,0])
        lapse=1+.04/(1+r2)
        A=np.stack([X[...,1]*X[...,2]/(1+r2),
                    X[...,0]*X[...,2]/(2+r2),
                    X[...,0]*X[...,1]/(1+r2)],axis=-1)
        C=np.stack([X[...,0]*X[...,1]/(1+r2),
                    X[...,1]*X[...,2]/(1+r2),
                    X[...,0]*X[...,2]/(1+r2)],axis=-1)
        B=em.curl(A,D);E=em.curl(C,D)
    root=np.sqrt(np.linalg.det(metric))
    G=(lapse/root)[...,None,None]*metric
    assert np.min(np.linalg.eigvalsh(G))>.5
    HD=np.einsum('...ij,...j->...i',G,E)
    HB=np.einsum('...ij,...j->...i',G,B)
    de=em.curl(HB,D);db=-em.curl(HD,D)
    W=np.multiply.outer(np.multiply.outer(h,h),h)
    power=lambda a,b:np.sum(W*(np.einsum('...i,...i->...',HD,a)+
                                 np.einsum('...i,...i->...',HB,b)))
    raw=power(de,db)
    total_flux=0.;satE=np.zeros_like(E);satB=np.zeros_like(B)
    nonnegative=0.;absflux=0.
    for axis in range(3):
        fw=np.multiply.outer(*[h for j in range(3) if j!=axis])
        for side,sgn in ((0,-1),(-1,1)):
            normal=np.zeros(3);normal[axis]=sgn
            cross=np.array([[0,-normal[2],normal[1]],
                            [normal[2],0,-normal[0]],
                            [-normal[1],normal[0],0]])
            for uv in np.ndindex((n,n)):
                ix=[slice(None)]*3;u=0
                for i in range(3):
                    if i==axis:ix[i]=side
                    else:ix[i]=uv[u];u+=1
                ix=tuple(ix)
                gg=G[ix];g6=np.zeros((6,6))
                g6[:3,:3]=gg;g6[3:,3:]=gg
                # Flux n dot (G D cross G B) = D^T (-G cross(n) G) B.
                M=-gg@cross@gg
                Q=np.zeros((6,6))
                Q[:3,3:]=M/2;Q[3:,:3]=M.T/2
                vals,vec=np.linalg.eigh(g6)
                sq=(vec*np.sqrt(vals))@vec.T
                inv=(vec/np.sqrt(vals))@vec.T
                eig,V=np.linalg.eigh(inv@Q@inv)
                # Exact frozen-coefficient Maxwell light speed in this
                # coordinate normal: alpha sqrt(h^{nn}), two polarizations.
                wave=lapse[ix]*np.sqrt(np.linalg.inv(metric[ix])[axis,axis])/2
                assert np.max(abs(np.sort(eig)-np.array([-wave,-wave,0,0,wave,wave])))<1e-10
                absQ=sq@((V*abs(eig))@V.T)@sq
                z=np.r_[E[ix],B[ix]]
                flux=z@Q@z
                expected=np.cross(HD[ix],HB[ix])@normal
                assert abs(flux-expected)<1e-12
                total_flux+=fw[uv]*flux
                absflux+=fw[uv]*abs(flux)
                nonnegative+=fw[uv]*(flux+2*z@absQ@z)
                # Symmetric characteristic penalty: P=2|Q| in the
                # full 6-field ADM energy symmetrizer G_6.
                sat=-2*np.linalg.solve(g6,absQ@z)/h[side]
                satE[ix]+=sat[:3];satB[ix]+=sat[3:]
    final=power(de+satE,db+satB)
    wrong=power(de-satE,db-satB)
    assert abs(raw+total_flux)<1e-10
    assert abs(final+nonnegative)<1e-10 and nonnegative>=-1e-12
    assert wrong>final and absflux>0
    print('BR315',mode,n,'SPD min eigen',np.min(np.linalg.eigvalsh(G)),
          'raw',raw,'flux',total_flux,'absolute face flux',absflux,
          'SAT',final,'target',-nonnegative,'wrong',wrong,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=7)
    p.add_argument('--mode',choices=('manufactured','original'),default='manufactured')
    a=p.parse_args();run(a.n,a.mode)
