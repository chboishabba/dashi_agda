"""Dipole transverse metric pullback, normalized RLC; not physical Earth calibration."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix,diags
from scipy.sparse.linalg import spsolve
from solar_earth_p0_planetary_shell import mesh
from solar_earth_p0_alfven_shell import sheet,arc


def metric(m,segments):
    v,f,edges,G,C,area,n,c,grad,mass=m
    # Smooth fixed support avoids changing the active cap under refinement.
    z=c[:,2]; use=np.flatnonzero((z>.12)&(z<.84)); z=z[use]; L=1/(1-z*z)
    theta=np.arccos(z); lon=np.arctan2(c[use,1],c[use,0]); st=np.sin(theta)
    et=np.c_[z*np.cos(lon),z*np.sin(lon),-st]; ep=np.c_[-np.sin(lon),np.cos(lon),np.zeros(len(z))]
    dt=-1/(2*L*np.sqrt(L-1)); taper=np.sin(np.pi*(z-.12)/.72)**2
    # dL dphi measure pulled back from the unit spherical footpoint area.
    label_area=area[use]*taper/(st*abs(dt))
    # P1 directional label gradients; mirror the SAME basis to south.
    g=grad[use]; g=g-g.__mul__(c[use,None,:]).sum(2)[:,:,None]*c[use,None,:]
    coeff=np.stack((np.einsum('fij,fj->fi',g,et)*dt[:,None],np.einsum('fij,fj->fi',g,ep)*st[:,None]),axis=1).reshape(-1,3)
    north=np.repeat(f[use],2,axis=0); ix={tuple(np.round(a,12)):i for i,a in enumerate(v)}
    south=np.array([[ix[tuple(np.round(v[i]*[1,1,-1],12))] for i in t] for t in north])
    def op(t): return coo_matrix((coeff.ravel(),(np.repeat(np.arange(len(t)),3),t.ravel())),shape=(len(t),len(v))).tocsr()
    # At fixed colatitude, projected scale factors h_L=sin^3(theta)/sqrt(1+3cos²theta), h_phi=L sin³(theta).
    bounds=theta[:,None]+(np.pi-2*theta[:,None])*np.linspace(0,1,segments+1)
    mid=(bounds[:,1:]+bounds[:,:-1])/2; q=np.cos(bounds)
    primitive=L[:,None]*(q*np.sqrt(1+3*q*q)+np.arcsinh(np.sqrt(3)*q)/np.sqrt(3))/2
    ds=primitive[:,:-1]-primitive[:,1:]
    ratio=L[:,None]*np.sqrt(1+3*np.cos(mid)**2)
    w=np.stack((label_area[:,None]*ratio,label_area[:,None]/ratio),axis=1).reshape(-1,segments)
    assert np.all(w>0) and np.all(ds>0) and np.allclose(ds.sum(1),arc(z))
    return op(north),op(south),np.repeat(ds,2,axis=0),w,use,L,bounds


def network(omega,ds,w):
    Z=(.12+1j*omega)/w
    if omega==0: a=1/(Z*ds); b=-a
    else:
        gamma=np.sqrt(Z*(1j*omega*w)); y=gamma/Z; u=gamma*ds
        a=y/np.tanh(u); b=-y/np.sinh(u)
    # Eliminate interior voltage nodes, retaining symmetric 2-port.
    left=a[:,0].copy(); coupling=b[:,0].copy(); right=a[:,0].copy()
    for k in range(1,a.shape[1]):
        d=right+a[:,k]; left-=coupling**2/d; coupling=-coupling*b[:,k]/d; right=a[:,k]-b[:,k]**2/d
    return Z,a,b,left,coupling,right


def reconstruct(a,b,vn,vs):
    n,k=a.shape; V=np.empty((n,k+1),complex); V[:,0]=vn; V[:,-1]=vs
    if k>1:
        diag=(a[:,:-1]+a[:,1:]).copy(); rhs=np.zeros((n,k-1),complex); rhs[:,0]-=b[:,0]*vn; rhs[:,-1]-=b[:,-1]*vs
        for i in range(1,k-1):
            q=b[:,i]/diag[:,i-1]; diag[:,i]-=q*b[:,i]; rhs[:,i]-=q*rhs[:,i-1]
        V[:,-2]=rhs[:,-1]/diag[:,-1]
        for i in range(k-3,-1,-1): V[:,i+1]=(rhs[:,i]-b[:,i+1]*V[:,i+2])/diag[:,i]
    il=a*V[:,:-1]+b*V[:,1:]; ir=-(b*V[:,:-1]+a*V[:,1:]); p0=(V[:,:-1]*il.conj()).real; p1=(V[:,1:]*ir.conj()).real
    assert np.max(abs(il[:,1:]-ir[:,:-1]),initial=0)<1e-9
    assert np.min(p0-p1)>-1e-10
    return V,np.c_[p0,p1[:,-1]],(p0-p1).sum(1)


def solve(m,r,omega,variant):
    N,S,ds,w,*_=r; v,f,_,_,_,area,n,c,grad,mass=m; K,ped,hall=sheet(m,variant)
    Z,a,b,yn,yx,ys=network(omega,ds,w)
    A=K+N.T@diags(yn)@N+S.T@diags(ys)@S+N.T@diags(yx)@S+S.T@diags(yx)@N
    g=.8*mass; source=2*v[:,0]*np.exp(-((abs(v[:,2])-.8)/.23)**2)
    phi=spsolve(A+diags(g),g*source); inc=g*(source-phi)
    vn=N@phi; vs=S@phi; V,power,loss=reconstruct(a,b,vn,vs)
    E=-np.einsum('fi,fij->fj',phi[f],grad); J=ped[:,None]*E+hall[:,None]*np.cross(n,E); heat=np.einsum('fi,fi->f',E.conj(),J).real
    # Independent integration of distributed line loss (not endpoint difference).
    from numpy.polynomial.legendre import leggauss
    t,q=leggauss(8); integ=np.zeros_like(ds)
    for tk,qk in zip((t+1)/2,q/2):
        if omega==0: I=(V[:,:-1]-V[:,1:])/(Z*ds)
        else:
            gamma=np.sqrt(Z*(1j*omega*w)); u=gamma*ds
            I=(gamma/Z)*(V[:,:-1]*np.cosh(u*(1-tk))-V[:,1:]*np.cosh(u*tk))/np.sinh(u)
        integ+=qk*Z.real*ds*abs(I)**2
    source_work=float(np.vdot(source,inc).real); source_loss=float(np.sum(abs(inc)**2/g)); sheet_loss=float(area@heat); line_loss=float(integ.sum())
    ledger=source_work-source_loss-sheet_loss-line_loss; residual=float(np.linalg.norm(A@phi-inc)); err=float(np.max(abs(integ.sum(1)-loss)))
    assert max(abs(ledger),residual,err,abs(inc.sum()))<1e-9
    return dict(phi=phi,E=E,J=J,heat=heat,power=power,source_work=source_work,source_loss=source_loss,sheet_loss=sheet_loss,line_loss=line_loss,mid_power=float(power[:,ds.shape[1]//2].sum()),ledger=ledger,continuity=residual,line_residual=err)


def main():
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True); rows=[]
    for level,segments in [(2,16),(3,16),(4,16),(5,16),(4,8),(4,32)]:
        m=mesh(level);r=metric(m,segments)
        for variant in (False,True):
            z=solve(m,r,1.,variant); rows.append(dict(level=level,segments=segments,channels=len(r[2]),variant=variant,**{k:v for k,v in z.items() if np.isscalar(v)}))
            if level==4 and segments==32:
                np.savez_compressed(a.out/('variant.npz' if variant else 'baseline.npz'),vertices=m[0],faces=m[1],centers=m[7],active_faces=r[4],L=r[5],theta=r[6],**z)
        print(rows[-1],flush=True)
    (a.out/'receipt.json').write_text(json.dumps(dict(scope='NORMALIZED_DIPOLE_METRIC_NOT_EARTH_CALIBRATION',rows=rows,physical_admission=False),indent=2)+'\n')
if __name__=='__main__':main()
