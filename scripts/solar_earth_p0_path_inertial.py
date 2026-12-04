"""Compatible finite inertial path transport; manufactured reference, no physical admission."""
import numpy as np
from scipy.sparse import csr_matrix, coo_matrix, block_diag, bmat, diags
from scipy.sparse.linalg import splu
from solar_earth_p0_path_current import weak_check
from solar_earth_p0_multifluid import cell
from solar_earth_p0_conservative_transport import step, kinetic


def velocity_trace(N,volumes,G,tails,heads,area):
    """Centered face number flux using supplied endpoint tangent and face measure.
    The face quadrature is a reference, not a certified physical dual volume.
    """
    N,volumes,G,tails,heads,area=map(lambda a:np.asarray(a,float),(N,volumes,G,tails,heads,area))
    nv,k=N.shape; ne=len(G)
    if G.shape!=(ne,nv) or volumes.shape!=(nv,) or area.shape!=(ne,) or tails.shape!=(ne,3) or heads.shape!=(ne,3): raise ValueError('face support')
    if not all(np.isfinite(a).all() for a in (N,volumes,G,tails,heads,area)) or np.any(N<=0) or np.any(volumes<=0) or np.any(area<=0): raise ValueError('positive face support')
    if not np.array_equal(G,np.sign(G)) or np.any((G==1).sum(1)!=1) or np.any((G==-1).sum(1)!=1): raise ValueError('incidence')
    if not np.allclose(np.linalg.norm(tails,axis=1),1) or not np.allclose(np.linalg.norm(heads,axis=1),1): raise ValueError('unit tangent')
    i=[];j=[];w=[]
    for e,g in enumerate(G):
        for a,t in ((int(np.argmin(g)),tails[e]),(int(np.argmax(g)),heads[e])):
            for s in range(k):
                i.extend([e*k+s]*3);j.extend(range(3*(a*k+s),3*(a*k+s)+3));w.extend(.5*area[e]*N[a,s]/volumes[a]*t)
    return coo_matrix((w,(i,j)),shape=(ne*k,nv*k*3)).tocsr()


def advance(base,K,L,G,C,x,N,P,U,mass,charge,formation,elements,volumes,tails,heads,area,fields,nu,dt,other):
    """Frozen midpoint Lorentz/drag then donor-positive momentum remap.
    No pressure, reactions, physical face calibration, or external actuation.
    """
    S,D,J=map(csr_matrix,base);K,L=map(csr_matrix,(K,L));G,C,x,N,P,U,mass,charge,formation,elements,volumes,fields,nu,other=map(lambda a:np.asarray(a,float),(G,C,x,N,P,U,mass,charge,formation,elements,volumes,fields,nu,other))
    nv,k=N.shape;n=len(x);ne=len(G)
    if not np.isfinite(dt) or dt<=0 or k<2 or charge.shape!=(k,) or mass.shape!=(k,) or charge[-1]!=0 or np.any(charge[:-1]==0) or np.any(mass<=0) or P.shape!=(nv,k,3) or U.shape!=(nv,) or np.any(U<0) or fields.shape!=(nv,3) or nu.shape!=(nv,k-1) or np.any(nu<=0) or C.shape!=(K.shape[1],nv) or L.shape!=(n,ne) or other.shape!=(K.shape[1],): raise ValueError('material support')
    if not all(np.isfinite(a).all() for a in (x,N,P,U,mass,charge,formation,elements,fields,nu,other)): raise ValueError('nonfinite material')
    weak_check(K,L,G,C)
    if np.linalg.norm((J@K).data)>1e-10: raise ValueError('not Maxwell gradient')
    W=velocity_trace(N,volumes,G,tails,heads,area)
    Q=coo_matrix((np.tile(charge,ne),(np.repeat(np.arange(ne),k),np.arange(ne*k))),shape=(ne,ne*k)).tocsr();B=L@Q@W
    blocks=[[],[],[]]
    for i in range(nv):
        sp=np.column_stack((N[i,:-1]/volumes[i],charge[:-1],mass[:-1],nu[i]))
        mats=cell(np.eye(3),np.zeros((3,3)),np.zeros((3,3)),fields[i],sp,N[i,-1]*mass[-1]/volumes[i],volumes[i])
        for out,a in zip(blocks,mats):out.append(a[3:,3:])
    Mv,Hv,Jv=[block_diag(a,format='csr') for a in blocks]
    M=block_diag((S,Mv),format='csr');A=bmat([[J-D,-B],[B.T,Jv-Hv]],format='csr')
    x0=np.r_[x,(P/(N[:,:,None]*mass[None,:,None])).ravel()]
    scale=diags(1/np.sqrt(M.diagonal()));Ms=(scale@M@scale).tocsc();As=(scale@A@scale).tocsc();z=x0/scale.diagonal()
    y=scale@splu((Ms-dt*As/2).tocsc()).solve((Ms+dt*As/2)@z);mid=(x0+y)/2;v=mid[n:];xm=mid[:n]
    F=dt*(W@v).reshape(ne,k);current=L@(F@charge)/dt
    heat=np.array([dt*(v[3*k*i:3*k*(i+1)]@blocks[1][i]@v[3*k*i:3*k*(i+1)]) for i in range(nv)])
    if np.any(heat< -1e-12*max(np.max(abs(heat)),1e-300)): raise ValueError('negative drag heat')
    Pmid=N[:,:,None]*mass[None,:,None]*y[n:].reshape(nv,k,3)
    tr=step(N,Pmid,U+heat,mass,charge,formation,elements,G,F,np.zeros((k,0)),np.zeros((nv,0)),np.zeros_like(P),np.zeros(nv))
    if np.any(tr['N']<=0): raise ValueError('reopen depleted species')
    other1=other-dt*(K.T@(D@xm));gauss=K.T@(S@(y[:n]-x))-C@((tr['N']-N)@charge)-(other1-other)
    field=.5*(y[:n]@(S@y[:n])-x@(S@x));kin=float(np.sum(kinetic(tr['N'],tr['P'],mass)-kinetic(N,P,mass)));thermal=float(np.sum(tr['U']-U));chemical=float(np.sum((tr['N']-N)@formation));loss=dt*(xm@(D@xm))
    work=float(dt*(xm@current));force_work=float(dt*(v@(B.T@xm)))
    frozen_kin=.5*(y[n:]@(Mv@y[n:])-x0[n:]@(Mv@x0[n:]))
    return dict(state=y[:n],N=tr['N'],P=tr['P'],U=tr['U'],other=other1,transfer=F,work=work,force_work=force_work,drag_heat=float(heat.sum()),mixing_heat=float(tr['mixing_heat'].sum()),field_change=float(field),kinetic_change=kin,thermal_change=thermal,chemical_change=chemical,loss=float(loss),energy_error=float(field+kin+thermal+chemical+loss),frozen_material_error=float(frozen_kin+heat.sum()-work),gauss_error=float(np.linalg.norm(gauss)),current_error=float(np.linalg.norm(current-B@v)),momentum_remap_error=float(np.linalg.norm(tr['P'].sum(axis=0)-Pmid.sum(axis=0))),physical_admission=False)
