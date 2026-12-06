"""Compatible path current for the existing spherical TM/TE radial chart.
Prescribed material transfers only; no transport law or physical admission.
"""
import numpy as np
from scipy.special import sph_harm_y
from scipy.sparse import coo_matrix, csr_matrix
from numpy.polynomial.legendre import leggauss


def harmonics(x,lmax):
    x=np.asarray(x,float); x=x/np.linalg.norm(x)
    th=np.arccos(np.clip(x[2],-1,1)); ph=np.arctan2(x[1],x[0]); st=np.sin(th)
    if st<1e-9: raise ValueError('polar chart')
    et=np.array([np.cos(th)*np.cos(ph),np.cos(th)*np.sin(ph),-st]); ep=np.array([-np.sin(ph),np.cos(ph),0.])
    scalar=[]; pol=[]
    for l in range(1,lmax+1):
        for m in range(-l,l+1):
            Y,d=sph_harm_y(l,abs(m),th,ph,diff_n=1)
            real=lambda a:a.real if m==0 else np.sqrt(2)*(a.real if m>0 else a.imag)
            scalar.append(real(Y)/np.sqrt(l*(l+1)))
            pol.append(real(et*d[0]+ep*d[1]/st)/np.sqrt(l*(l+1)))
    pol=np.array(pol); return np.array(scalar),pol,np.cross(x,pol)


def chart(rows,lmax,vertices,edges,nstate,earth_radius=6371200.,order=16):
    """One radial cell, vertex (fraction, unit direction), oriented radial or angular paths.
    L maps signed edge charge/time to Maxwell current; L.T maps fields to path voltage.
    C_left/right deposit minus the corresponding scalar potential (weak Gauss sign).
    Radial interpolation uses the same midpoint k as the radial_cell owner.
    """
    m=lmax*(lmax+2); z,d,_=rows[0]; rmid=earth_radius+z
    if len(rows)!=2*m or any(a!=z or b!=d for a,b,_ in rows): raise ValueError('radial support')
    ts=np.array([a for a,_ in vertices],float); dirs=np.array([x for _,x in vertices],float)
    if not np.isfinite(ts).all() or np.any((ts<0)|(ts>1)) or not np.isfinite(dirs).all() or np.any(abs(np.linalg.norm(dirs,axis=1)-1)>1e-10): raise ValueError('vertex support')
    scal=np.array([harmonics(x,lmax)[0] for x in dirs]); C0=-(scal*(1-ts[:,None])).T; C1=-(scal*ts[:,None]).T
    ii=[];jj=[];vv=[];G=np.zeros((len(edges),len(vertices)))
    nodes,weights=leggauss(order)
    for e,(a,b) in enumerate(edges):
        if a==b or not (0<=a<len(vertices) and 0<=b<len(vertices)): raise ValueError('edge support')
        G[e,a]=-1; G[e,b]=1
        def add(row,val):
            ix,c=row
            for j,w in zip(ix,c): ii.append(j);jj.append(e);vv.append(float(val*w))
        if np.linalg.norm(dirs[a]-dirs[b])<1e-12:
            # w is a cellwise radial E coordinate: -w Y/r_mid.
            for j,(_,_,maps) in enumerate(rows[:m]):
                # j=0..2 -> l=1; j=3..7 -> l=2, etc.
                l=int(np.floor(np.sqrt(j+1)))
                add(maps[3],-d*(ts[b]-ts[a])*scal[a,j]*np.sqrt(l*(l+1))/rmid)
        elif ts[a]==ts[b]:
            # Great-circle arc, tangent E=u/r; r cancels in E dot dx.
            ca=float(np.clip(dirs[a]@dirs[b],-1,1)); angle=np.arccos(ca)
            if angle>=np.pi-1e-9 or angle<=1e-12: raise ValueError('arc chart')
            tangent=(dirs[b]-ca*dirs[a])/np.sin(angle);tor=np.zeros(m)
            for t,w in zip((nodes+1)*angle/2,weights*angle/2):
                x=np.cos(t)*dirs[a]+np.sin(t)*tangent; dx=-np.sin(t)*dirs[a]+np.cos(t)*tangent
                tor+=w*(harmonics(x,lmax)[2]@dx)
            values=np.r_[scal[b]-scal[a],tor]
            for j,(_,_,maps) in enumerate(rows):
                add(maps[0],(1-ts[a])*values[j]);add(maps[1],ts[a]*values[j])
        else: raise ValueError('split path into radial and angular edges')
    L=coo_matrix((vv,(ii,jj)),shape=(nstate,len(edges))).tocsr()
    return L,G,C0,C1


def weak_check(K,L,G,C,tol=1e-11):
    """Check geometric commutation before any material transfer is applied."""
    A=csr_matrix(K).T@L; B=C@G.T; A=A.toarray()
    err=np.linalg.norm(A+B)/max(np.linalg.norm(A),np.linalg.norm(B),1e-300)
    if err>tol: raise ValueError('noncommuting path current')
    return float(err)


def deposit(L,G,C,K,transfer,charge,dt):
    """Same transfer creates both material charge and Ampere current."""
    if not np.isfinite(dt) or dt<=0: raise ValueError('time support')
    F=np.asarray(transfer,float);q=np.asarray(charge,float)
    if F.shape!=(len(G),len(q)) or not np.isfinite(F).all() or not np.isfinite(q).all(): raise ValueError('transfer support')
    weak_check(K,L,G,C)
    flux=F@q; current=L@flux/dt; delta=G.T@flux
    error=np.linalg.norm(C@delta+dt*(K.T@current))/max(np.linalg.norm(C@delta),np.linalg.norm(dt*(K.T@current)),1e-300)
    if error>1e-9: raise ValueError('unpaid weak charge')
    return current,delta,float(error)
