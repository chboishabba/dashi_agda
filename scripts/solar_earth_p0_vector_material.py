"""Conservative material attachment to causal vector reference, conditional only.
Supplied reactions/transport, not predictive rates or physical actuator law.
"""
import numpy as np
from scipy.sparse import csr_matrix,coo_matrix,block_diag,diags
from scipy.sparse.linalg import splu
from scipy.special import sph_harm_y
from solar_earth_p0_causal_vector import RE
from solar_earth_p0_integrated_trace import modes
from solar_earth_p0_vector_trace import vector_basis
from solar_earth_p0_multifluid import cell
from solar_earth_p0_conservative_transport import step as transport,kinetic


def electric_trace(rows,lmax,xyz,nstate):
    """Cell-midpoint E in Cartesian axes: u/r tangent, -w/r radial (TM)."""
    n=np.asarray(xyz,float);n=n/np.linalg.norm(n);theta=np.arccos(n[2]);phi=np.arctan2(n[1],n[0]);B=vector_basis(n,lmax);mm=modes(lmax)
    z,d,_=rows[0];r=RE+z
    if len(rows)!=2*len(mm) or any(a!=z or b!=d for a,b,_ in rows): raise ValueError('incompatible radial support')
    ii=[];jj=[];vv=[]
    def add(v,row):
        ids,coef=row
        for j,c in zip(ids,coef):
            ii.extend(range(3));jj.extend([j]*3);vv.extend(v*c/r)
    for j,(_,_,maps) in enumerate(rows):
        add(B[:,j]/2,maps[0]);add(B[:,j]/2,maps[1])
        if j<len(mm):
            l,m=mm[j];Y=sph_harm_y(l,abs(m),theta,phi)
            Y=Y.real if m==0 else np.sqrt(2)*(Y.real if m>0 else Y.imag)
            add(-n*Y,maps[3])
    return coo_matrix((vv,(ii,jj)),shape=(3,nstate)).tocsr()


def attach(base,traces,volumes,fields,N,mass,charge,temperature,rates):
    """Reuse frozen local material owner; lift through the same E trace."""
    S,D,J=base;n=S.shape[0];v,k=N.shape;dim=n+3*v*k
    if len(traces)!=v or np.any(N<=0) or np.any(temperature<=0) or charge[-1]!=0 or np.any(charge[:-1]==0): raise ValueError('material support')
    Z=csr_matrix((dim-n,dim-n));M=block_diag((S,Z),format='csc');H=block_diag((D,Z),format='csc');Q=block_diag((J,Z),format='csc')
    heats=[];nu=[]
    for i,P in enumerate(traces):
        P=csr_matrix(P);V=volumes[i];ns=N[i]/V;freq=np.asarray(rates(ns,temperature[i]),float);nu.append(freq)
        sp=np.column_stack((ns[:-1],charge[:-1],mass[:-1],freq))
        A,B,C=cell(np.eye(3),np.zeros((3,3)),np.eye(3),fields[i],sp,ns[-1]*mass[-1],V)
        A[:3,:3]=0 # dummy local field metric; existing Maxwell storage is retained
        T=block_diag((P,csr_matrix((3*k,dim-n))),format='lil')
        T[3:,n+3*k*i:n+3*k*(i+1)]=np.eye(3*k);T=T.tocsr()
        M=M+T.T@csr_matrix(A)@T;h=T.T@csr_matrix(B)@T;H=H+h;Q=Q+T.T@csr_matrix(C)@T;heats.append(h.tocsc())
    return M.tocsc(),H.tocsc(),Q.tocsc(),heats,np.asarray(nu)


def advance(base,traces,volumes,fields,x,N,T,mass,charge,cv,formation,elements,G,transfer,stoich,extent,impulse,external,rates,ports,incident,dt,load,weak=None):
    """Frozen electromagnetic/drag step, conservative material remap, rebuild.
    `weak=(gradient,charge_lift)` optionally enforces same-current weak continuity.
    No weak map means no Gauss/species continuity admission.
    """
    n=base[0].shape[0];v,k=N.shape;M,H,J,heats,nu=attach(base,traces,volumes,fields,N,mass,charge,T,rates)
    P=block_diag((csr_matrix(ports),csr_matrix((3*v*k,0))),format='csc');L=block_diag((csr_matrix(load),csr_matrix((3*v*k,3*v*k))),format='csc')
    C=diags(1/np.sqrt(M.diagonal()));A=(C@(J-H-L-P@P.T)@C).tocsc();S=(C@M@C).tocsc();z=x/C.diagonal();f=2*(C@P@incident)
    y=C@splu((S-dt*A/2).tocsc()).solve((S+dt*A/2)@z+dt*f);mid=(x+y)/2
    out=incident-P.T@mid;natural=dt*(incident@incident-out@out);useful=dt*(mid@(L@mid));background=dt*(mid[:n]@(base[1]@mid[:n]))
    heat=np.array([dt*(mid@(h@mid)) for h in heats]);U=N@cv*T;Uheat=U+heat
    Pmom=N[:,:,None]*mass[None,:,None]*y[n:].reshape(v,k,3)
    current=sum((traces[i].T@(N[i,:-1]*charge[:-1]@mid[n+3*k*i:n+3*k*(i+1)].reshape(k,3)[:-1]) for i in range(v)),np.zeros(n))
    # Ampere receives exactly the negative of the current used for material work.
    current_error=np.linalg.norm(current+J[:n,n:]@mid[n:])/max(1.,np.linalg.norm(current))
    tr=transport(N,Pmom,Uheat,mass,charge,formation,elements,G,transfer,stoich,extent,impulse,external)
    N1=tr['N'];T1=tr['U']/(N1@cv)
    if np.any(N1<=0) or np.any(T1<=0): raise ValueError('reopen depleted material')
    if weak is not None:
        grad,lift=weak;grad=csr_matrix(grad);lift=np.asarray(lift,float)
        if grad.shape[0]!=n or lift.shape!=(grad.shape[1],v): raise ValueError('weak charge map')
        if np.linalg.norm((base[2]@grad).data)>1e-10: raise ValueError('not a Maxwell gradient')
        predicted=-dt*(grad.T@current);actual=lift@((N1-N)@charge)
        if np.linalg.norm(predicted-actual)>1e-9*max(np.linalg.norm(predicted),np.linalg.norm(actual),1e-30): raise ValueError('same-current weak charge mismatch')
    y[n:]=(tr['P']/(N1[:,:,None]*mass[None,:,None])).ravel()
    M1,_,_,_,nu1=attach(base,traces,volumes,fields,N1,mass,charge,T1,rates)
    field_kinetic=.5*(y@(M1@y)-x@(M@x));thermal=float(np.sum(tr['U']-U));chemical=float(np.sum((N1-N)@formation));storage=field_kinetic+thermal+chemical
    residual=natural+external.sum()-useful-background-storage
    return dict(state=y,N=N1,T=T1,nu=nu,nu_next=nu1,current=current,current_error=float(current_error),natural=float(natural),useful=float(useful),background_loss=float(background),drag_heat=float(heat.sum()),thermal=thermal,chemical=chemical,storage=float(storage),residual=float(residual),transport_residual=float(tr['energy_residual']),weak_charge_checked=weak is not None,physical_admission=False)
