"""Passive overdamped path closure; no calibrated transport or actuator law."""
import numpy as np
from scipy.sparse import csr_matrix,diags
from scipy.sparse.linalg import splu
from solar_earth_p0_path_current import weak_check
from solar_earth_p0_conservative_transport import step


def advance(base,K,L,G,C,x,N,U,mass,charge,formation,elements,mobility,dt,other):
    """Frozen positive number mobility [counts/(J s)] on each edge/species.
    Zero-inertia drift, no pressure, reactions, imposed transfer or momentum store.
    Signed path voltage produces the same species transfer and Ampere current.
    Rebuild mobility from returned inventory/temperature before subsequent steps.
    """
    S,D,J=map(csr_matrix,base);K,L=map(csr_matrix,(K,L));G,C,x,N,U,mass,charge,formation,elements,mobility,other=map(lambda a:np.asarray(a,float),(G,C,x,N,U,mass,charge,formation,elements,mobility,other))
    v,k=N.shape;n=len(x);e=len(G)
    if not np.isfinite(dt) or dt<=0 or mobility.shape!=(e,k) or G.shape!=(e,v) or C.shape!=(K.shape[1],v) or L.shape!=(n,e) or other.shape!=(K.shape[1],): raise ValueError('coordinate support')
    if not all(np.isfinite(a).all() for a in (x,N,U,mass,charge,formation,elements,mobility,other)) or np.any(mobility<0) or np.any(N<=0) or np.any(U<0): raise ValueError('unpaid positive material support')
    weak_check(K,L,G,C)
    if np.linalg.norm((J@K).data)>1e-10: raise ValueError('not Maxwell gradient')
    if not np.array_equal(G,np.sign(G)) or np.any((G==1).sum(1)!=1) or np.any((G==-1).sum(1)!=1): raise ValueError('incidence')
    cond=mobility@(charge**2);H=L@diags(cond)@L.T
    scale=diags(1/np.sqrt(S.diagonal()));M=(scale@S@scale).tocsc();A=(scale@(J-D-H)@scale).tocsc()
    z=x/scale.diagonal();y=scale@splu((M-dt*A/2).tocsc()).solve((M+dt*A/2)@z);mid=(x+y)/2
    voltage=L.T@mid;F=dt*mobility*voltage[:,None]*charge[None,:];current=L@(F@charge)/dt
    edge_heat=(F*charge[None,:]*voltage[:,None]).sum(1)
    if np.any(edge_heat<0): raise ValueError('negative drift heat')
    # Internal friction heat shared equally by the actual edge endpoints.
    heat=abs(G).T@edge_heat/2
    P=np.zeros((v,k,3));tr=step(N,P,U+heat,mass,charge,formation,elements,G,F,np.zeros((k,0)),np.zeros((v,0)),P,np.zeros(v))
    if np.any(tr['N']<=0): raise ValueError('reopen depleted species')
    other1=other-dt*(K.T@(D@mid))
    # Count differences, not subtraction of two large absolute charge inventories.
    gauss=K.T@(S@(y-x))-C@((tr['N']-N)@charge)-(other1-other)
    change=.5*(y@(S@y)-x@(S@x));loss=dt*(mid@(D@mid));material=float((tr['U']-U).sum()+np.sum((tr['N']-N)@formation))
    return dict(state=y,N=tr['N'],U=tr['U'],other=other1,transfer=F,field_work=float(dt*(mid@current)),heat=float(heat.sum()),loss=float(loss),field_change=float(change),material_change=material,energy_error=float(change+loss+material),gauss_error=float(np.linalg.norm(gauss)),current_error=float(np.linalg.norm(current-H@mid)),charge_error=float(np.linalg.norm(tr['charge_residual'])),physical_admission=False)
