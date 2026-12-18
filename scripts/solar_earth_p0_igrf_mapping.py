"""Variational IGRF13 internal-field mapping; not external magnetosphere."""
import argparse,json,math
from pathlib import Path
import numpy as np
from numba import njit
from scipy.integrate import solve_ivp
from scipy.sparse import coo_matrix
R=1+150/6371.2
CAP=4.

def coefficients(values):
    g=np.zeros((14,14)); h=g.copy(); j=0
    for n in range(1,14):
        for m in range(n+1):
            w=math.sqrt((2 if m else 1)*math.factorial(n-m)/math.factorial(n+m))
            g[n,m]=w*values[j]; j+=1
            if m: h[n,m]=w*values[j]; j+=1
    if j!=len(values): raise ValueError('coefficient count')
    return g,h

@njit(cache=True)
def field(x,g,h):
    r=np.sqrt(x@x); ct=x[2]/r; st=np.sqrt(x[0]**2+x[1]**2)/r
    if st<1e-10: raise ValueError('polar chart')
    ph=np.arctan2(x[1],x[0]); cp=np.cos(ph); sp=np.sin(ph)
    P=np.zeros((14,14)); D=P.copy(); P[0,0]=1.
    for m in range(14):
        if m:
            P[m,m]=(2*m-1)*st*P[m-1,m-1]; D[m,m]=(2*m-1)*(ct*P[m-1,m-1]+st*D[m-1,m-1])
        if m<13:
            P[m+1,m]=(2*m+1)*ct*P[m,m]; D[m+1,m]=(2*m+1)*(-st*P[m,m]+ct*D[m,m])
        for n in range(m+2,14):
            P[n,m]=((2*n-1)*ct*P[n-1,m]-(n+m-1)*P[n-2,m])/(n-m)
            D[n,m]=((2*n-1)*(-st*P[n-1,m]+ct*D[n-1,m])-(n+m-1)*D[n-2,m])/(n-m)
    br=0.; bt=0.; bp=0.
    for n in range(1,14):
        fac=r**(-n-2)
        for m in range(n+1):
            c=np.cos(m*ph); s=np.sin(m*ph); a=g[n,m]*c+h[n,m]*s
            br+=(n+1)*fac*a*P[n,m]; bt-=fac*a*D[n,m]; bp-=fac*m*(-g[n,m]*s+h[n,m]*c)*P[n,m]/st
    return np.array([br*st*cp+bt*ct*cp-bp*sp,br*st*sp+bt*ct*sp+bp*cp,br*ct-bt*st])

@njit(cache=True)
def velocity(x,g,h,sign):
    b=field(x,g,h); return sign*b/np.sqrt(b@b)

@njit(cache=True)
def rhs(y,g,h,sign,eps):
    x=y[:3]; J=y[3:].reshape(3,2); b=velocity(x,g,h,sign); A=np.empty((3,3))
    for k in range(3):
        d=np.zeros(3);d[k]=eps
        A[:,k]=(velocity(x+d,g,h,sign)-velocity(x-d,g,h,sign))/(2*eps)
    return np.concatenate((b,(A@J).ravel()))

def trace(x,U,g,h,segments=24,variational=True,rtol=2e-9,eps=2e-5):
    sign=1. if x@field(x,g,h)>0 else -1.
    def hit(t,y): return np.linalg.norm(y[:3])-R
    hit.terminal=True;hit.direction=-1
    def cap(t,y): return np.linalg.norm(y[:3])-CAP
    cap.terminal=True;cap.direction=1
    fun=(lambda t,y:rhs(y,g,h,sign,eps)) if variational else (lambda t,y:velocity(y,g,h,sign))
    y=np.r_[x,U.ravel()] if variational else x
    a=solve_ivp(fun,(0,25),y,events=(hit,cap),rtol=rtol,atol=rtol/30,dense_output=True,max_step=.08)
    if not a.success: raise ValueError(a.message)
    status='return' if len(a.t_events[0]) else 'cap' if len(a.t_events[1]) else 'limit'
    if not variational: return status,a.y[:3,-1]
    t=np.linspace(0,a.t[-1],segments+1); mid=(t[1:]+t[:-1])/2; ys=a.sol(t).T; zm=a.sol(mid).T
    def gram(z):
        B=np.array([field(x,g,h) for x in z[:,:3]]); b=B/np.linalg.norm(B,axis=1)[:,None]
        J=z[:,3:].reshape(-1,3,2); Jp=J-b[:,:,None]*np.einsum('si,sij->sj',b,J)[:,None,:]
        return np.einsum('sik,sil->skl',Jp,Jp),B
    G,B=gram(ys); gm,_=gram(zm); flux=np.linalg.norm(B,axis=1)*np.sqrt(np.linalg.det(G)); flux0=abs(field(x,g,h)@(x/R))
    metric=np.sqrt(np.linalg.det(gm))[:,None,None]*np.linalg.inv(gm)
    assert np.min(np.linalg.eigvalsh(metric))>0 and np.max(abs(np.linalg.det(metric)-1))<1e-9
    x1=ys[-1,:3]; bn=velocity(x1,g,h,sign); normal=x1/np.linalg.norm(x1)
    if abs(bn@normal)<1e-5: raise ValueError('grazing endpoint')
    Jhit=(np.eye(3)-np.outer(bn,normal)/(bn@normal))@ys[-1,3:].reshape(3,2)
    return dict(status=status,xyz=ys[:,:3],B=B,Jhit=Jhit,metric=metric,ds=np.diff(t),flux_error=float(np.max(abs(flux/flux0-1))),length=float(t[-1]),condition=float(np.max(np.linalg.cond(gm))),shear=float(np.max(abs(metric[:,0,1])/np.sqrt(metric[:,0,0]*metric[:,1,1]))))

def validate_field(inp,g,h):
    errors=[]
    for lat,lon,alt,*ref in inp['grid']:
        p,l=np.radians([lat,lon]); n=6378.137/np.sqrt(1-.00669437999014*np.sin(p)**2)
        x=np.array([(n+alt)*np.cos(p)*np.cos(l),(n+alt)*np.cos(p)*np.sin(l),(n*(1-.00669437999014)+alt)*np.sin(p)])/6371.2
        Q=np.array([[-np.sin(p)*np.cos(l),-np.sin(p)*np.sin(l),np.cos(p)],[-np.sin(l),np.cos(l),0],[-np.cos(p)*np.cos(l),-np.cos(p)*np.sin(l),-np.sin(p)]])
        errors.append(np.linalg.norm(Q@field(x,g,h)-ref))
    if max(errors)>.05: raise ValueError('main field reference mismatch')
    return max(errors)

def bundle(inp,segments):
    g,h=coefficients(inp['coeffs']); err=validate_field(inp,g,h); rows=[]
    for il,lat in enumerate((20,35,50,60)):
        low,high=np.radians([(12.5,27.5,42.5,55)[il],(27.5,42.5,55,67.5)[il]])
        weight=R*R*(np.sin(high)-np.sin(low))*np.pi/6
        for lon in range(0,360,30):
            p,l=np.radians([lat,lon]); x=R*np.array([np.cos(p)*np.cos(l),np.cos(p)*np.sin(l),np.sin(p)])
            U=np.array([[-np.sin(p)*np.cos(l),-np.sin(l)],[-np.sin(p)*np.sin(l),np.cos(l)],[np.cos(p),0]])
            a=trace(x,U,g,h,segments); a.update(lat=lat,lon=lon,U=U,weight=weight,orientation=float(x@field(x,g,h)))
            delta=1e-4; cols=[]
            for k in range(2):
                xp=x+delta*U[:,k];xm=x-delta*U[:,k];xp*=R/np.linalg.norm(xp);xm*=R/np.linalg.norm(xm)
                sp,ep=trace(xp,U,g,h,variational=False);sm,em=trace(xm,U,g,h,variational=False)
                if sp!=a['status'] or sm!=a['status']: break
                cols.append((ep-em)/(2*delta))
            a['fd_error']=float(np.linalg.norm(np.column_stack(cols)-a['Jhit'])/np.linalg.norm(a['Jhit'])) if len(cols)==2 else None
            rows.append(a)
        print('traced latitude',lat,flush=True)
    return rows,err

def trace_matrix(m,x,J):
    v,f,_,_,_,area,n,_,grad,_=m
    k=np.einsum('fi,fi->f',n,v[f[:,0]]); den=n@x; valid=np.flatnonzero(den>0)
    y=x[None,:]*(k[valid]/den[valid])[:,None]; bary=1/3+np.einsum('fij,fj->fi',grad[valid],y-v[f[valid]].mean(1))
    good=np.flatnonzero(bary.min(1)>=-1e-10)
    if not len(good): raise ValueError('no return face')
    i=valid[good[0]]; D=(k[i]/den[i])*(np.eye(3)-np.outer(x,n[i])/den[i]); T=(grad[i]@D@J).T
    if np.max(abs(T.sum(1)))>1e-9: raise ValueError('constant trace')
    return f[i],T

def footprint_matrix(m,x,J,width):
    """Finite label-space compact-kernel regression on the shell, not calibrated aperture."""
    v=m[0]; mass=m[-1]; n=x/R
    dot=np.clip(v@n,-1.,1.); theta=np.arccos(dot)
    fac=np.divide(theta,np.sin(theta),out=np.ones_like(theta),where=abs(np.sin(theta))>1e-12)
    tangent=R*fac[:,None]*(v-dot[:,None]*n)
    labels=tangent@np.linalg.pinv(J).T
    d=np.sqrt(np.sum(labels**2,axis=1))/(3*width)
    w=mass*np.maximum(0.,1-d)**4*(1+4*d)*np.maximum(0.,dot)**4
    X=np.c_[np.ones(len(v)),labels]; gram=X.T@(w[:,None]*X)
    if np.linalg.cond(gram)>1e8: raise ValueError('unresolved footprint')
    T=np.linalg.solve(gram,X.T*w)[1:]
    if np.max(abs(T.sum(1)))>1e-9: raise ValueError('constant footprint')
    return np.arange(len(v)),T

def ports(m,rows,width=None):
    north=[];south=[];ni=[];si=[];used=[]
    for a in rows:
        if a['status']!='return' or a['orientation']>=0 or a['fd_error'] is None: continue
        if a['flux_error']>1e-5 or a['fd_error']>1e-4: raise ValueError('mapping accuracy')
        trace_op=trace_matrix if width is None else lambda m,x,J:footprint_matrix(m,x,J,width)
        i,T=trace_op(m,a['xyz'][0],a['U']);j,S=trace_op(m,a['xyz'][-1],a['Jhit'])
        north.append(T);south.append(S);ni.append(i);si.append(j);used.append(a)
    def op(ids,val):
        ids=np.asarray(ids);val=np.asarray(val);n=len(ids)
        out=coo_matrix((val.ravel(),(np.repeat(np.arange(2*n),ids.shape[1]),np.repeat(ids,2,axis=0).ravel())),shape=(2*n,len(m[0]))).tocsr();out.eliminate_zeros();return out
    return op(ni,north),op(si,south),used

def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('out',type=Path);p.add_argument('--segments',type=int,default=24);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    inp=json.loads(a.input.read_text()); rows,err=bundle(inp,a.segments)
    rec=dict(scope='IGRF13_INTERNAL_GEOMETRY_NOT_MAGNETOSPHERE',year=inp['year'],source_blob=inp['source_blob'],max_reference_error_nT=err,segments=a.segments,geometry=[{k:v for k,v in x.items() if k not in ('xyz','B','Jhit','metric','ds','U')} for x in rows],physical_admission=False)
    (a.out/'geometry.json').write_text(json.dumps(rec,indent=2)+'\n')
    np.savez_compressed(a.out/'mapping.npz',**{k:np.array([x[k] for x in rows]) for k in rows[0] if k!='fd_error'},fd_error=np.array([np.nan if x['fd_error'] is None else x['fd_error'] for x in rows]))
    print('reference error',err,'max flux error',max(x['flux_error'] for x in rows),'max FD error',max(x['fd_error'] for x in rows if x['fd_error'] is not None),flush=True)
if __name__=='__main__':main()
