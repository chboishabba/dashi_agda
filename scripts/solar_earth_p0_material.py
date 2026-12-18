"""Local collisional material and rank-limited ion LOS inversion.
Inputs must already share a calibrated geographic cell, time, and SI frame.
No atmospheric profile, event admission, or collision model is fabricated.
"""
import numpy as np

def cross_matrix(b):
    x,y,z=b
    return np.array([[0,-z,y],[z,0,-x],[-y,x,0.]])

def material(B,species):
    # Species rows: density [m^-3], signed charge [C], mass [kg], nu [s^-1].
    B=np.asarray(B,dtype=float); species=np.asarray(species,dtype=float)
    if B.shape!=(3,) or species.ndim!=2 or species.shape[1]!=4 or not len(species):
        raise ValueError('invalid local geometry')
    if not np.isfinite(B).all() or not np.isfinite(species).all():
        raise ValueError('nonfinite source')
    mag=np.linalg.norm(B)
    if mag<=0 or np.any(species[:,0]<0) or np.any(species[:,1]==0) or np.any(species[:,2:]<=0):
        raise ValueError('unpaid material or unmagnetized limit')
    b=B/mag; par=np.outer(b,b); perp=np.eye(3)-par; K=cross_matrix(b)
    sigma=np.zeros((3,3)); mobilities=[]; ped=0.; hall=0.; parallel=0.
    for n,q,m,nu in species:
        omega=q*mag/m; den=nu*nu+omega*omega
        mu=(q/m)*(par/nu+(nu*perp-omega*K)/den)
        mobilities.append(mu); sigma+=n*q*mu
        pref=n*q*q/m; ped+=pref*nu/den; hall-=pref*omega/den; parallel+=pref/nu
    envelope=np.sum(species[:,0]*np.abs(species[:,1]))/(2*mag)
    return sigma,np.array(mobilities),ped,hall,parallel,envelope

def los_invert(directions,velocity,error,neutral,ion_mobility,rtol=1e-10):
    # Explicit single-ion velocity model; no pressure gradient or inertia.
    # Each beam must belong to the same modeled cell/time, not simply a radar integration.
    D,v,s,u,mu=map(lambda x:np.asarray(x,dtype=float),(directions,velocity,error,neutral,ion_mobility))
    if D.ndim!=2 or D.shape[1]!=3 or v.shape!=(len(D),) or s.shape!=v.shape or u.shape!=(3,) or mu.shape!=(3,3):
        raise ValueError('incompatible LOS data')
    if not len(D) or not all(np.isfinite(x).all() for x in (D,v,s,u,mu)) or np.any(s<=0) or not 0<rtol<1:
        raise ValueError('invalid observation or uncertainty')
    if not np.allclose(np.linalg.norm(D,axis=1),1):
        raise ValueError('beam vectors must be normalized')
    A=(D@mu)/s[:,None]; y=(v-D@u)/s
    U,d,Vh=np.linalg.svd(A,full_matrices=True)
    rank=int(np.sum(d>rtol*d[0])) if len(d) and d[0]>0 else 0
    basis=Vh[:rank].T; null=Vh[rank:].T
    E=basis@((U[:,:rank].T@y)/d[:rank])
    return dict(rank=rank, E_neutral_minimum_norm=E, nullspace=null,
                weighted_residual=y-A@E, singular_values=d,
                complete_E_observed=rank==3)

def selftest():
    rng=np.random.default_rng(369); checks=0
    for _ in range(64):
        B=rng.normal(size=3)*5e-5
        q=1.602176634e-19; n=1e11
        sp=[[n,-q,9.1093837e-31,1000.],[n,q,2.656e-26,20.]]
        S,mu,p,h,a,bound=material(B,sp)
        E=rng.normal(size=3)*.01; u=rng.normal(size=3)*100
        # Independently replay the three-coordinate species momentum equation.
        for row,M in zip(sp,mu):
            ns,qs,m,nu=row; w=M@E
            assert np.allclose(m*nu*w-qs*np.cross(w,B),qs*E,rtol=1e-10,atol=1e-32); checks+=1
        assert np.isclose(E@S@E,sum(ns*m*nu*np.linalg.norm(M@E)**2 for (ns,qs,m,nu),M in zip(sp,mu)),rtol=1e-9,atol=1e-20); checks+=1
        assert 0<=p<=bound and np.linalg.eigvalsh((S+S.T)/2).min()>0; checks+=1
        D=np.eye(3); v=D@(u+mu[1]@E)
        full=los_invert(D,v,np.ones(3),u,mu[1]); assert full['rank']==3 and np.allclose(full['E_neutral_minimum_norm'],E); checks+=1
        partial=los_invert(D[:1],v[:1],np.ones(1),u,mu[1]); assert partial['rank']==1 and partial['nullspace'].shape==(3,2); checks+=1
        assert np.allclose(D[:1]@mu[1]@partial['nullspace'],0,atol=1e-9); checks+=1
        assert np.allclose(D[:1]@(u+mu[1]@partial['E_neutral_minimum_norm']),v[:1]); checks+=1
    print(f'{checks}/{checks} synthetic material and LOS controls PASS')
if __name__=='__main__': selftest()
