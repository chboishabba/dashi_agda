"""Direct normalized rectangular Maxwell blocks; no dense fine solve in acquisition.
For the archived atmosphere, pass its time-by-height column impulse array.
Uniform identity Hodge; not SI or a general heterogeneous atmosphere.
See Docs/roadmaps/AtmosphericCoarseOperatorsP020261210.md.
"""
import math
import numpy as np
from scipy.fft import dst, idstn
from scipy.sparse import block_diag, diags, eye, kron

def modal_geometry(nx,nz,column):
    if not 0 <= column <= nx: raise ValueError('column outside mesh')
    k=np.arange(1,nx+1); l=np.arange(1,nz+1)
    omega=np.sqrt((2*np.sin(np.pi*k/(2*(nx+1))))[None,:]**2+(2*np.sin(np.pi*l/(2*(nz+1))))[:,None]**2)
    horizontal=np.sqrt(2/(nx+1))*(np.sin(np.pi*k*column/(nx+1))-np.sin(np.pi*k*(column+1)/(nx+1)))
    if column==nx: horizontal=np.sqrt(2/(nx+1))*np.sin(np.pi*k*nx/(nx+1))
    return omega,horizontal

def acquire(source,nx,column,dt,budget):
    """Uniform-in-time L2 omitted transverse state bound, zero initial field."""
    if dt<=0 or budget<0 or not np.all(np.isfinite(source)): raise ValueError('invalid input')
    nt,nz=source.shape; omega,h=modal_geometry(nx,nz,column)
    z=dst(source,type=1,axis=1,norm='ortho')
    a=dt*omega/2; inv=1/(1+1j*a); rot=(1-1j*a)*inv
    factor=h[None,:]/omega
    l1=np.sum(abs(z),axis=0)[:,None]
    variation=(abs(z[0])+np.max(abs(z),axis=0)+np.sum(abs(np.diff(z,axis=0)),axis=0))[:,None]
    bounds=abs(factor)*np.minimum(l1*abs(inv),variation/(dt*omega))
    mask=np.ones(omega.shape,bool); omitted2=0.
    for flat in np.argsort(bounds.ravel()):
        b=float(bounds.flat[flat]); new=omitted2+b*b
        if new>budget**2: break
        omitted2=new; mask.flat[flat]=False
    selected=np.nonzero(mask); zz=np.zeros(mask.sum(),complex)
    r=rot[selected]; b=inv[selected]*factor[selected]
    history=[]
    for row in z:
        zz=r*zz-b*row[selected[0]]
        history.append(zz.copy())
    return dict(omega=omega,h=h,z=z,factor=factor,mask=mask,bounds=bounds,history=np.array(history),bound=math.sqrt(omitted2),updates=int(nt*mask.sum()))

def curl_transpose(face):
    nz,nx=face.shape; ex=np.zeros((nz+1,nx)); ez=np.zeros((nz,nx+1))
    ex[:-1]+=face; ex[1:]-=face; ez[:,1:]+=face; ez[:,:-1]-=face
    return np.r_[ex.ravel(),ez.ravel()]

def source_edges(source,nx,column):
    nz=len(source); ex=np.zeros((nz+1,nx)); ez=np.zeros((nz,nx+1)); ez[:,column]=source
    return np.r_[ex.ravel(),ez.ravel()]

def lift(result,source,nx,column,tick):
    """Requested state only: exact longitudinal part + admitted transverse modes."""
    omega=result['omega']; z=result['z'][:tick+1].sum(axis=0)
    e=np.zeros_like(omega); b=np.zeros_like(omega); mask=result['mask']
    e[mask]=result['history'][tick].real; b[mask]=result['history'][tick].imag
    cumulative_f=result['factor']*z[:,None]
    E=-source_edges(source[:tick+1].sum(axis=0),nx,column)+curl_transpose(idstn((e+cumulative_f)/omega,type=1,norm='ortho'))
    return np.r_[E,idstn(b,type=1,norm='ortho').ravel()]

def node_mass(n,r):
    s=(r+1)*(2*r+1)/(6*r); off=(r*r-1)/(6*r)
    d=np.full(n+1,2*s-1);d[[0,-1]]=s
    return diags([np.full(n,off),d,np.full(n,off)],[-1,0,1],format='csr')

def direct(nx,nz,r):
    """Direct spatial coarse Hodge matrices, not fine assembly then compression."""
    M=block_diag([kron(node_mass(nz,r),eye(nx))/r,kron(eye(nz),node_mass(nx,r))/r],format='csr')
    K=eye(nx*nz,format='csr')/(r*r)
    return M,K

def direct_source(row,nx,nz,r,col):
    p=np.zeros(nz*(nx+1));i=min(col//r,nx-1);t=(col-i*r)/r
    sums=row.reshape(nz,r).sum(axis=1)/r
    p.reshape(nz,nx+1)[:,i]=(1-t)*sums;p.reshape(nz,nx+1)[:,i+1]=t*sums
    return np.r_[np.zeros(nx*(nz+1)),p]

if __name__=='__main__':
    # Standalone source-off and all-prefix reduction control.
    rng=np.random.default_rng(369)
    source=rng.normal(size=(24,12))
    fine=acquire(source,9,4,.15,0)
    for budget in (0,1,5,10):
        coarse=acquire(source,9,4,.15,budget)
        errors=[np.linalg.norm(lift(fine,source,9,4,t)-lift(coarse,source,9,4,t)) for t in range(len(source))]
        assert max(errors)<=coarse['bound']+1e-10
    zero=np.zeros_like(source); q=acquire(zero,9,4,.15,0)
    assert not np.any(lift(q,zero,9,4,23))
    M,K=direct(3,4,3)
    assert M.shape==(31,31) and K.shape==(12,12)
    print('standalone operator controls passed')
