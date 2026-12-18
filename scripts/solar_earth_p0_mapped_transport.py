"""Two-channel mapped transport on the same shell; normalized constitutive model."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.sparse import block_diag,diags,bmat,vstack
from scipy.sparse.linalg import spsolve,splu
from numpy.polynomial.legendre import leggauss
from solar_earth_p0_planetary_shell import mesh
from solar_earth_p0_alfven_shell import sheet
from solar_earth_p0_igrf_mapping import ports


def line_blocks(w,ds,omega):
    z=.12+1j*omega;y=1j*omega
    if omega==0: a=1/(z*ds);b=-a
    else:
        gam=np.sqrt(z*y);a=gam/z/np.tanh(gam*ds);b=-gam/z/np.sinh(gam*ds)
    return a[...,None,None]*w,b[...,None,None]*w


def reduce(a,b):
    l=a[:,0].copy();c=b[:,0].copy();r=l.copy()
    for i in range(1,a.shape[1]):
        d=r+a[:,i];l-=c@np.linalg.solve(d,c.transpose(0,2,1));c=-c@np.linalg.solve(d,b[:,i]);r=a[:,i]-b[:,i]@np.linalg.solve(d,b[:,i])
    return l,c,r


def reconstruct(a,b,vn,vs):
    n,k=a.shape[:2];V=np.empty((n,k+1,2),complex);V[:,0]=vn;V[:,-1]=vs
    diag=(a[:,:-1]+a[:,1:]).copy();rhs=np.zeros((n,k-1,2,1),complex);rhs[:,0]=-b[:,0]@vn[...,None];rhs[:,-1]-=b[:,-1]@vs[...,None]
    for i in range(1,k-1):
        q=np.linalg.solve(diag[:,i-1].transpose(0,2,1),b[:,i].transpose(0,2,1)).transpose(0,2,1);diag[:,i]-=q@b[:,i];rhs[:,i]-=q@rhs[:,i-1]
    V[:,-2]=np.linalg.solve(diag[:,-1],rhs[:,-1])[...,0]
    for i in range(k-3,-1,-1):V[:,i+1]=np.linalg.solve(diag[:,i],rhs[:,i]-b[:,i+1]@V[:,i+2,:,None])[...,0]
    il=(a@V[:,:-1,:,None]+b@V[:,1:,:,None])[...,0];ir=-(b@V[:,:-1,:,None]+a@V[:,1:,:,None])[...,0]
    assert np.max(abs(il[:,1:]-ir[:,:-1]))<1e-8
    p0=np.einsum('nki,nki->nk',V[:,:-1].conj(),il).real;p1=np.einsum('nki,nki->nk',V[:,1:].conj(),ir).real
    assert np.min(p0-p1)>-1e-9
    return V,il,ir,np.c_[p0,p1[:,-1]]


def solve(m,rows,omega,variant,diagonal=False,width=None):
    N,S,used=ports(m,rows,width);ds=np.array([a['ds'] for a in used]);w=np.array([a['metric']*a['weight'] for a in used])
    if diagonal: w=w*np.eye(2)
    a,b=line_blocks(w,ds,omega);l,c,r=reduce(a,b)
    L,C,Rr=map(lambda x:block_diag(list(x),format='csr'),(l,c,r));K,ped,hall=sheet(m,variant)
    v,f,_,_,_,area,n,_,grad,mass=m;g=.8*mass;source=2*v[:,0]*np.exp(-((abs(v[:,2])-.8)/.23)**2)
    if width is None:
        A=K+N.T@L@N+S.T@Rr@S+N.T@C@S+S.T@C.T@N
        phi=spsolve(A+diags(g),g*source)
    else:
        # Same operator, low-rank port elimination; no dense planetary matrix.
        T=vstack((N,S),format='csr');Y=bmat([[L,C],[C.T,Rr]],format='csr');fac=splu((K+diags(g)).astype(complex).tocsc());x0=fac.solve(g*source);Z=fac.solve(T.T.toarray().astype(complex));phi=x0-Z@np.linalg.solve(np.eye(T.shape[0])+Y@(T@Z),Y@(T@x0))
    inc=g*(source-phi);vn=(N@phi).reshape(-1,2);vs=(S@phi).reshape(-1,2)
    V,il,ir,p=reconstruct(a,b,vn,vs);iN=il[:,0].ravel();iS=-ir[:,-1].ravel()
    cont=np.linalg.norm(K@phi+N.T@iN+S.T@iS-inc)
    E=-np.einsum('fi,fij->fj',phi[f],grad);J=ped[:,None]*E+hall[:,None]*np.cross(n,E);heat=np.einsum('fi,fi->f',E.conj(),J).real
    nodes,weights=leggauss(12);loss=0.;z=.12+1j*omega
    for t,q in zip((nodes+1)/2,weights/2):
        if omega==0: I=(w@(V[:,:-1]-V[:,1:])[...,None])[...,0]/(z*ds[...,None])
        else:
            gam=np.sqrt(z*1j*omega);u=gam*ds;v0=V[:,:-1]*np.cosh(u*(1-t))[...,None]-V[:,1:]*np.cosh(u*t)[...,None];I=(w@v0[...,None])[...,0]*(gam/z/np.sinh(u))[...,None]
        invI=np.linalg.solve(w,I[...,None])[...,0];loss+=q*.12*np.sum(ds*np.einsum('nki,nki->nk',I.conj(),invI).real)
    source_work=np.vdot(source,inc).real;source_loss=np.sum(abs(inc)**2/g);sheet_loss=area@heat;ledger=source_work-source_loss-sheet_loss-loss;line_err=abs(np.sum(p[:,0]-p[:,-1])-loss)
    rng=np.random.default_rng(369);x=rng.normal(size=len(v));j=rng.normal(size=N.shape[0]);adj=max(abs((T@x)@j-x@(T.T@j)) for T in (N,S))
    assert max(abs(ledger),cont,line_err,adj,abs(inc.sum()))<1e-8
    return dict(phi=phi,E=E,J=J,heat=heat,power=p,xyz=np.array([x['xyz'] for x in used]),B=np.array([x['B'] for x in used]),metric=np.array([x['metric'] for x in used]),source_work=float(source_work),source_loss=float(source_loss),sheet_loss=float(sheet_loss),line_loss=float(loss),mid_power=float(p[:,p.shape[1]//2].sum()),ledger=float(ledger),continuity=float(cont),line_residual=float(line_err),adjoint_residual=float(adj),tubes=len(used))


def main():
    p=argparse.ArgumentParser();p.add_argument('root',type=Path);args=p.parse_args();d=np.load(args.root/'mapping.npz');rows=[{k:d[k][i] for k in d.files} for i in range(len(d['lat']))];summary=[]
    for level in (2,3,4):
        m=mesh(level)
        for omega in (0.,1.,2.):
            for variant in (False,True):
                z=solve(m,rows,omega,variant);summary.append(dict(level=level,omega=omega,variant=variant,diagonal=False,**{k:x for k,x in z.items() if np.isscalar(x)}))
                if level==4 and omega==1.: np.savez_compressed(args.root/('variant.npz' if variant else 'baseline.npz'),vertices=m[0],faces=m[1],**z)
        print('solved level',level,flush=True)
    for variant in (False,True):
        z=solve(m,rows,1.,variant,True);summary.append(dict(level=4,omega=1.,variant=variant,diagonal=True,**{k:x for k,x in z.items() if np.isscalar(x)}))
    for level in (2,3,4,5):
        m=mesh(level)
        for variant in (False,True):
            try: z=solve(m,rows,1.,variant,width=.18)
            except ValueError as e:
                if str(e)!='unresolved footprint': raise
                summary.append(dict(level=level,omega=1.,variant=variant,width=.18,rejected=str(e)));continue
            summary.append(dict(level=level,omega=1.,variant=variant,diagonal=False,width=.18,**{k:x for k,x in z.items() if np.isscalar(x)}))
            if level==4: np.savez_compressed(args.root/('footprint_variant.npz' if variant else 'footprint_baseline.npz'),vertices=m[0],faces=m[1],**z)
        print('solved footprint level',level,flush=True)
    rec=dict(scope='IGRF13_INTERNAL_GEOMETRY_NORMALIZED_TRANSPORT_NOT_EARTH_CALIBRATION',solves=summary,physical_admission=False)
    (args.root/'transport.json').write_text(json.dumps(rec,indent=2)+'\n')
    print(json.dumps(summary[-4:],indent=2))
if __name__=='__main__':main()
