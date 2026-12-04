"""Conditional cold-plasma slabs and branch-network work weld.
No physical Earth source, material change or boundary completion inferred.
RMS phasors exp(+i omega t); common power-normalized wave coordinates.
"""
import json
import numpy as np
from scipy.constants import epsilon_0, mu_0, elementary_charge, proton_mass, electron_mass
from scipy.linalg import block_diag

def circular_admittance(B,sp,omega):
    """Same frozen-neutral momentum law as multifluid.conductivity.
    Parallel propagation, signed B along common oriented path axis.
    Circular basis eigenvalues of cross(B) are +/- i B.
    Collisionless limit allowed away from poles; no artificial damping.
    """
    sp=np.asarray(sp,float)
    if sp.ndim!=2 or sp.shape[1]!=4 or not len(sp) or not np.isfinite(sp).all() or np.any(sp[:,0]<=0) or np.any(sp[:,1]==0) or np.any(sp[:,2]<=0) or np.any(sp[:,3]<0) or not np.isfinite([B,omega]).all() or omega<=0:raise ValueError('material')
    n,q,m,nu=sp.T
    den=nu[:,None]+1j*(omega+q[:,None]*B/m[:,None]*np.array([1.,-1.]))
    if np.any(den==0):raise ValueError('unresolved cyclotron pole')
    return 1j*omega*epsilon_0+np.sum((n*q*q/m)[:,None]/den,axis=0)

def slab(B,sp,omega,d,yref):
    """Constant planar transverse slab, unit area, same real admittance on both ends.
    No flux-tube area/curvature, oblique or kinetic closure is implied.
    Return two independent circular scattering matrices in a common basis.
    """
    if not np.isfinite([d,yref]).all() or min(d,yref)<=0:raise ValueError('slab support')
    Y=circular_admittance(B,sp,omega);z=1j*omega*mu_0;g=np.sqrt(z*Y)
    # Select decaying root; collisionless propagating limit has positive Im.
    g=np.where((g.real==0)&(g.imag<0),-g,g)
    # At cutoff use the exact gamma->0 limit of the slab scattering.
    out=[]
    for k in range(2):
        t=g[k]*d
        if abs(t)<1e-7:
            u=1+0j;v=d*(1+t*t/6);w=u+t*t/2
            den=2*w+v*(z*yref+Y[k]/yref)
            r=v*(z*yref-Y[k]/yref)/den;tr=2/den
        else:
            yc=g[k]/z;r0=(yref-yc)/(yref+yc);e=np.exp(-t)
            den=1-r0*r0*e*e
            if abs(den)<1e-14:raise ValueError('unresolved slab denominator')
            r=r0*(1-e*e)/den;tr=(1-r0*r0)*e/den
        S=np.array([[r,tr],[tr,r]],complex)
        if np.linalg.norm(S,2)>1+1e-8:raise ValueError('unresolved passive slab')
        out.append(S)
    return np.array(out),g

def network(S,external,U,return_lift=False):
    """Connect internal ports by a unitary permutation/frame map a_i=U b_i.
    Retain unsupported ports externally; never replace them by zero or a load.
    External ports may be source, receiver, or unresolved, tagged by caller.
    """
    S=np.asarray(S,complex);external=np.asarray(external,int);U=np.asarray(U,complex)
    n=len(S)
    if S.shape!=(n,n) or not np.isfinite(S).all() or external.ndim!=1 or len(set(external))!=len(external) or np.any(external<0) or np.any(external>=n):raise ValueError('port support')
    internal=np.array([k for k in range(n) if k not in set(external)],int)
    if U.shape!=(len(internal),)*2 or not np.isfinite(U).all() or not np.allclose(U.conj().T@U,np.eye(len(internal)),atol=1e-10):raise ValueError('unpaid power-preserving link')
    D=np.eye(n)-S.conj().T@S
    if np.linalg.eigvalsh(D).min()<-1e-8:raise ValueError('nonpassive input')
    X=np.zeros((n,len(external)),complex);X[external]=np.eye(len(external))
    if len(internal):
        A=np.eye(len(internal))-U@S[np.ix_(internal,internal)]
        if np.linalg.cond(A)>1e12:raise ValueError('unresolved internal resonance')
        X[internal]=np.linalg.solve(A,U@S[np.ix_(internal,external)])
    T=(S@X)[external];G=X.conj().T@D@X
    residual=float(np.linalg.norm(np.eye(len(external))-T.conj().T@T-G))
    if residual>1e-7:raise ValueError('unresolved network ledger')
    return (T,G,residual,X) if return_lift else (T,G,residual)

def receiving(T,G,source,receiver,unresolved):
    """Matched receiver/unresolved reference terminations only; no incident waves
    on those ports in this conditional diagnostic. Unknown physical returns remain open.
    """
    T,G=map(lambda x:np.asarray(x,complex),(T,G));n=len(T)
    s,r,u=map(lambda x:np.asarray(x,int),(source,receiver,unresolved))
    if sorted(np.r_[s,r,u].tolist())!=list(range(n)):raise ValueError('port partition')
    def power(ix):
        V=T[np.ix_(ix,s)];return V.conj().T@V
    out=dict(reflected=power(s),receiver=power(r),unresolved_outgoing=power(u),environment=G[np.ix_(s,s)])
    residual=float(np.linalg.norm(np.eye(len(s))-sum(out.values())))
    if residual>1e-7:raise ValueError('unresolved partition')
    return out,residual

def selftest():
    rng=np.random.default_rng(369);checks=0;worst=0.;split=0.
    for f in (.01,.1,1,7.83,32):
        for B in (1e-6,1e-5,5e-5):
            for mass in (proton_mass,16*proton_mass):
                sp=[[1e8,-elementary_charge,electron_mass,.1],[1e8,elementary_charge,mass,.1]]
                S,g=slab(B,sp,2*np.pi*f,20000.,1/376.730313668)
                H,_=slab(B,sp,2*np.pi*f,10000.,1/376.730313668)
                for a,b in zip(S,H):
                    T,G,e=network(block_diag(b,b),[0,3],np.array([[0,1],[1,0]]))
                    err=float(np.linalg.norm(T-a));split=max(split,err);worst=max(worst,e)
                    assert err<1e-8;checks+=1
                    assert np.linalg.eigvalsh(G).min()>-1e-8;checks+=1
    for _ in range(32):
        A=rng.normal(size=(6,6))+1j*rng.normal(size=(6,6));A*=.8/np.linalg.norm(A,2)
        T,G,e=network(A,[0,1,2,3],np.array([[0,1],[1,0]]));q,e2=receiving(T,G,[0,1],[2],[3]);worst=max(worst,e,e2)
        assert max(e,e2)<1e-10;checks+=1
        assert all(np.linalg.eigvalsh(x).min()>-1e-10 for x in q.values());checks+=1
    print(json.dumps(dict(checks=checks,max_split_error=split,max_ledger_error=worst,physical_admission=False)))
if __name__=='__main__':selftest()
