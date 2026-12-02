"""Finite conservative material transport on the actual Whitney tetrahedra.

Shared nonnegative count transport for all species and neutral precursors;
mean drift momentum retained and mixing heat paid. Kinematic transport
map supplied, no force law for neutral bulk flow, no continuum charge-
current coupling or pressure-work claim.
"""
import numpy as np
from solar_population_event import MASS,CHARGE

def transfer_pairs(simplices):
    faces={};pairs=set()
    from itertools import combinations
    for i,t in enumerate(simplices):
        for face in combinations(t,3):
            face=tuple(sorted(face))
            if face in faces:pairs.add(tuple(sorted((faces[face],i))))
            else:faces[face]=i
    return pairs

def transport(P,tets,volume,pop,pool,heat,current):
    P,V,n,N,H,x=map(lambda a:np.asarray(a,float),(P,volume,pop,pool,heat,current))
    k=len(V)
    if P.shape!=(k,k) or len(tets)!=k or n.shape!=(k,3) or N.shape!=(k,2) or H.shape!=(k,) or x.shape!=(k,9):
        raise ValueError('transport chart')
    if not all(np.isfinite(a).all() for a in (P,V,n,N,H,x)) or min(V)<=0 or min(P.min(),n.min(),N.min(),H.min())<0 or not np.allclose(P.sum(axis=0),1.,rtol=0,atol=1e-12):
        raise ValueError('conservative transport domain')
    adj=transfer_pairs(tets)
    for i,j in zip(*np.nonzero(P)):
        if i!=j and tuple(sorted((i,j))) not in adj:raise ValueError('nonadjacent material transfer')
    count=V[:,None]*n;neutral=V[:,None]*N
    z=x.reshape(k,3,3);weight=count*MASS[None,:];scale=np.sqrt(weight)
    if np.any(z[count==0]!=0):raise ValueError('empty current slot')
    velocity=np.divide(np.sign(CHARGE)[None,:,None]*z,scale[:,:,None],out=np.zeros_like(z),where=scale[:,:,None]>0)
    mass_new=P@weight;count_new=P@count;neutral_new=P@neutral
    momentum=np.einsum('ij,jsk->isk',P,weight[:,:,None]*velocity)
    vnew=np.divide(momentum,mass_new[:,:,None],out=np.zeros_like(momentum),where=mass_new[:,:,None]>0)
    out=np.sign(CHARGE)[None,:,None]*np.sqrt(mass_new)[:,:,None]*vnew
    # Direct positive sum; no subtractive cancellation when velocities coincide.
    mix=np.zeros(k)
    for i,j in zip(*np.nonzero(P)):
        mix[i]+=P[i,j]*np.sum(weight[j,:,None]*(velocity[j]-vnew[i])**2)/2
    new_heat=P@H+mix
    new_n=count_new/V[:,None];new_N=neutral_new/V[:,None]
    if not np.allclose(count.sum(axis=0),count_new.sum(axis=0),rtol=1e-10,atol=0) or not np.allclose(neutral.sum(axis=0),neutral_new.sum(axis=0),rtol=1e-10,atol=0):
        raise ValueError('population conservation')
    if not np.allclose(new_n[:,0],new_n[:,1:].sum(axis=1),rtol=1e-10,atol=0):
        raise ValueError('neutrality')
    p0=np.sum(weight[:,:,None]*velocity,axis=0);p1=momentum.sum(axis=0)
    if np.linalg.norm(p1-p0)>1e-10*max(np.linalg.norm(weight[:,:,None]*velocity),1e-300):
        raise ValueError('momentum conservation')
    defect=(np.sum(out*out)-np.sum(z*z))/2+new_heat.sum()-H.sum()
    if abs(defect)>1e-9*max(np.sum(z*z),H.sum(),mix.sum(),1e-300):raise ValueError('transport work')
    return new_n,new_N,new_heat,out.reshape(k,9),dict(mixing_J=float(mix.sum()),defect_J=float(defect),physical_admission=False)

def fixture():
    tets=[(0,1,2,3),(0,1,2,4)]
    p=np.array([[2.,1.,1.],[2.,1.,1.]])
    x=np.zeros((2,9));x[0,0]=1.;x[1,0]=-1.
    n,N,H,z,r=transport([[.5,.5],[.5,.5]],tets,[1.,1.],p,np.ones((2,2)),[0.,0.],x)
    assert np.allclose(n,p) and np.allclose(z,0.) and abs(H.sum()-1.)<1e-12
    try:transport([[0.,1.],[1.,0.]],[(0,1,2,3),(4,5,6,7)],[1.,1.],p,np.ones((2,2)),[0.,0.],x)
    except ValueError:pass
    else:raise AssertionError('nonlocal transport')
    # Three cells with pairwise shared faces, a closed circulation.
    t=[(0,1,2,3),(0,1,2,4),(0,1,3,4)]
    xyz=np.array([[0.,0.,0.],[1.,0.,0.],[0.,1.,0.],[0.,0.,1.],[0.,-1.,1.]])
    P,r=face_flux_map(t,[1.,1.,1.],xyz,{(0,1):1.,(1,2):1.,(0,2):-1.},.1)
    assert np.allclose(P.sum(axis=0),1) and np.allclose(P@np.ones(3),1)
    primal,d=transport_jvp([[.5,.5],[.5,.5]],tets,[1.,1.],p,np.ones((2,2)),[0.,0.],x,np.zeros_like(p),np.zeros((2,2)),np.zeros(2),x)
    assert np.allclose(d[3],0.) and abs(d[2].sum()-2.)<1e-12
    print('PASS conservative adjacent population, momentum and mixing heat controls',flush=True)

def face_flux_map(tets,volume,xyz,flux,dt):
    """First-order upwind count chart from signed volumetric flux (m³/s).
    Each key is (lower cell ID,higher cell ID), positive lower -> higher.
    Closed fixed-volume mesh: divergence-free supplied flux required.
    Does not derive flow velocity, pressure, electromagnetic force or work.
    """
    V=np.asarray(volume,float);xyz=np.asarray(xyz,float);n=len(V)
    if len(tets)!=n or np.any(V<=0) or not np.isfinite(V).all() or not np.isfinite(xyz).all() or not np.isfinite(dt) or dt<=0:raise ValueError('face flux chart')
    adj=transfer_pairs(tets);P=np.eye(n);div=np.zeros(n);receipts=[]
    for (i,j),rate in flux.items():
        if (i,j) not in adj or not np.isfinite(rate):raise ValueError('invalid oriented face')
        face=sorted(set(tets[i])&set(tets[j]))
        if len(face)!=3:raise ValueError('face incidence')
        a,b,c=xyz[face];area=np.linalg.norm(np.cross(b-a,c-a))/2
        if area<=0:raise ValueError('face metric')
        div[i]+=rate;div[j]-=rate
        src,dst=(i,j) if rate>=0 else (j,i)
        part=dt*abs(rate)/V[src];P[dst,src]+=part;P[src,src]-=part
        receipts.append(dict(face=face,source=src,target=dst,area_m2=float(area),normal_speed_m_s=float(abs(rate)/area),fraction=float(part)))
    scale=max(sum(abs(v) for v in flux.values()),1e-300)
    if np.linalg.norm(div,np.inf)>1e-12*scale:raise ValueError('fixed-volume divergence-free chart')
    if np.any(P<0) or not np.allclose(P.sum(axis=0),1,rtol=0,atol=1e-12):raise ValueError('advective Courant bound')
    if not np.allclose(P@V,V,rtol=1e-12,atol=0):raise ValueError('volume preservation')
    return P,receipts



def transport_jvp(P,tets,volume,pop,pool,heat,current,dpop,dpool,dheat,dcurrent):
    """Fixed P, strictly positive old/new density branch of original
    transport. Geometry and mass fixed; no differentiation through a
    change of upwind sign, support or volume.
    """
    P,V,n,N,H,x,dn,dN,dH,dx=map(lambda a:np.asarray(a,float),(P,volume,pop,pool,heat,current,dpop,dpool,dheat,dcurrent))
    primal=transport(P,tets,V,n,N,H,x)
    if np.any(n<=0) or np.any(primal[0]<=0):raise ValueError('transport positive support required')
    k=len(V);weight=V[:,None]*n*MASS;dw=V[:,None]*dn*MASS
    z=x.reshape(k,3,3);dz=dx.reshape(k,3,3);sign=np.sign(CHARGE)[None,:,None]
    v=sign*z/np.sqrt(weight)[:,:,None]
    dv=sign*dz/np.sqrt(weight)[:,:,None]-.5*v*(dw/weight)[:,:,None]
    mass=P@weight;dmass=P@dw
    momentum=np.einsum('ij,jsk->isk',P,weight[:,:,None]*v)
    dmomentum=np.einsum('ij,jsk->isk',P,dw[:,:,None]*v+weight[:,:,None]*dv)
    vnew=momentum/mass[:,:,None];dvnew=(dmomentum-dmass[:,:,None]*vnew)/mass[:,:,None]
    dout=sign*(np.sqrt(mass)[:,:,None]*dvnew+.5*(dmass/np.sqrt(mass))[:,:,None]*vnew)
    dmix=np.zeros(k)
    for i,j in zip(*np.nonzero(P)):
        delta=v[j]-vnew[i];ddelta=dv[j]-dvnew[i]
        dmix[i]+=P[i,j]*(np.sum(dw[j,:,None]*delta**2)/2+np.sum(weight[j,:,None]*delta*ddelta))
    result=(P@(V[:,None]*dn)/V[:,None],P@(V[:,None]*dN)/V[:,None],P@dH+dmix,dout.reshape(k,9))
    # Differential kinetic/thermal identity on the same signed momentum map.
    defect=np.sum(primal[3]*result[3])-np.sum(x*dx)+result[2].sum()-dH.sum()
    scale=max(np.sum(abs(primal[3]*result[3])),np.sum(abs(x*dx)),np.sum(abs(result[2])),np.sum(abs(dH)),1e-300)
    if abs(defect)>1e-9*scale:raise ValueError('transport tangent work')
    return primal,result

if __name__=='__main__':fixture()
