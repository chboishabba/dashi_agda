"""Original F8 all-sector characteristic response; finite comparison, not acceptance."""
import argparse
import hashlib
import json
import time
from pathlib import Path
import numpy as np


def split(y,n,m):
    return y[:3*n*m].reshape(3,n,m),y[3*n*m:3*n*m+4],y[3*n*m+4:]


def project(y,n,m,mixed,neumann):
    y=y.copy();(p,R,L),u,ut=split(y,n,m)
    p[0,mixed]=0
    R[-1]=0                       # only incoming exterior characteristic
    want=neumann(p[0],u,ut)
    L[0]=R[0]-2*want             # normal derivative, not value projection
    L[0,mixed]=-R[0,mixed]       # homogeneous mixed-normal Dirichlet
    return y


def transport(R,L,N,dx,F,Nn,v):
    # R_t-N R_n, L_t+N L_n. First-order one-sided, no ghost acceleration.
    dR=np.zeros_like(R);dL=np.zeros_like(L)
    dR[:-1]=N[:-1,None]*(R[1:]-R[:-1])/dx+F[:-1]+Nn[:-1,None]*v[:-1]
    dL[1:]=-N[1:,None]*(L[1:]-L[:-1])/dx+F[1:]-Nn[1:,None]*v[1:]
    return dR,dL


def step(y,t,dt,fix,rhs):
    a=rhs(t,fix(t,y));b=rhs(t+dt/2,fix(t+dt/2,y+dt*a/2))
    c=rhs(t+dt/2,fix(t+dt/2,y+dt*b/2));d=rhs(t+dt,fix(t+dt,y+dt*c))
    return fix(t+dt,y+dt*(a+2*b+2*c+d)/6)


def selftest():
    # Independent exact outgoing half-space wave p=(t-x)_+^4.
    errors=[]
    for n in (101,201,401):
        x=np.linspace(0,1,n);dx=x[1];N=np.ones(n);Nn=np.zeros(n);z=np.zeros((n,1));mixed=np.array([],int)
        def fix(t,y):return project(y,n,1,mixed,lambda p,u,ut:np.array([-4*t**3]))
        def rhs(t,y):
            (p,R,L),u,ut=split(y,n,1);v=(R+L)/2
            dR,dL=transport(R,L,N,dx,z,Nn,v)
            return np.r_[v.ravel(),dR.ravel(),dL.ravel(),np.zeros(8)]
        y=np.zeros(3*n+8);steps=int(np.ceil(.2/(.2*dx)));dt=.2/steps
        for i in range(steps):y=step(y,i*dt,dt,fix,rhs)
        (p,R,L),_,_=split(y,n,1);target=np.maximum(.2-x,0)**4
        err=float(np.max(abs(p[:,0]-target)));errors.append(err)
        assert np.max(abs(R))==0 and np.max(abs(p[-1]))<1e-16
        assert abs(p[0,0]-target[0])<1e-12
        print('outgoing wave',n,'max field error',err,flush=True)
    assert errors[1]<.65*errors[0] and errors[2]<.65*errors[1]
    y=np.arange(3*5*3+8,dtype=float);out=project(y,5,3,np.array([1]),lambda p,u,ut:np.array([2.,3.,4.]))
    (p,R,L),_,_=split(out,5,3)
    assert p[0,1]==0 and L[0,1]==-R[0,1] and np.all(R[-1]==0)
    np.testing.assert_array_equal((R[0]-L[0])[[0,2]]/2,[2.,4.])
    print('PASS outgoing-wave refinement, mixed boundary rank and incoming-only outer projection')


def run(work,j,dt_requested,zero):
    from scipy.interpolate import CubicSpline
    import check_f8_original_retarded_all_sector as owner
    from check_f8_original_wall_geometry_history import consume
    owner.pins();sp=work/'source.npz';data=owner.load(sp,source_identity(sp))
    cfg=json.loads(str(data['config']))
    if str(data['identity'])!=owner.identity(cfg):raise ValueError('source identity mismatch')
    ts=data['t'];x=data['n'];n=len(x);m=15;k=float(data['k'][j]);dx=x[1]-x[0]
    if n<4 or len(ts)<4 or len(data['Q'])!=len(ts) or not np.allclose(np.diff(x),dx):raise ValueError('incomplete source')
    if not 0<ts[-1]-ts[0]<x[-1]-x[0]:raise ValueError('short causal collar only')
    Q,C,Rsrc,G,Qraw=[CubicSpline(ts,np.zeros_like(data[key][:,j]) if zero else data[key][:,j],axis=0) for key in ('Q_reduced','C','R','gauge_quadratic','Q')]
    mixed=np.array([i for i,(a,b) in enumerate(owner.IDS) if a<4 and b==4])
    fun=owner.coefficients();steps=int(np.ceil((ts[-1]-ts[0])/min(dt_requested,.15*dx,.15/(1+k))))
    clocks=np.linspace(ts[0],ts[-1],steps+1);dt=clocks[1]-clocks[0]
    token=hashlib.sha256(json.dumps(dict(source_sha=sha(sp),owner_sha=sha(Path(owner.__file__)),implementation=sha(Path(__file__)),k=k,steps=steps,zero=zero),sort_keys=True).encode()).hexdigest()
    file=work/('characteristic_zero' if zero else 'characteristic_response')/('mode_%d.npz'%j)
    def rows(t,p,pt,u,ut):
        want,acc,T,skew=owner.boundary(t,k,owner.unpack(p),owner.unpack(pt),u,ut,C(t),Rsrc(t))
        want[4,4]-=2*G(t)[0,4]
        return owner.pack(want),acc,T,skew
    def fix(t,y):return project(y,n,m,mixed,lambda p,u,ut:rows(t,p,np.zeros_like(p),u,ut)[0])
    def rhs(t,y):
        (p,R,L),u,ut=split(y,n,m);v=(R+L)/2;w=(R-L)/2
        a,c,N,Nn,Nt=map(np.asarray,zip(*(owner.geo(t,s) for s in x)))
        pt=N[:,None]*v;F=np.empty_like(p);q=owner.pack(Q(t))
        for i,s in enumerate(x):
            Bt,_,_,B3,V=fun(t,s)
            F[i]=(Nn[i]-3*N[i]*c[i]/a[i])*w[i]-N[i]*k*k/a[i]**2*p[i]+Bt@v[i]+(1j*k/t*B3+V)@p[i]/N[i]-2*N[i]*q[i]-Nt[i]/N[i]*v[i]
        dR,dL=transport(R,L,N,dx,F,Nn,v)
        want,acc,_,_=rows(t,p[0],pt[0],u,ut)
        np.testing.assert_allclose(w[0,np.setdiff1d(np.arange(m),mixed)],want[np.setdiff1d(np.arange(m),mixed)],rtol=1e-10,atol=1e-12)
        return np.r_[pt.ravel(),dR.ravel(),dL.ravel(),ut,acc]
    def observe(t,y):
        (p,R,L),u,ut=split(y,n,m);N=np.array([owner.geo(t,s)[2] for s in x]);pt=N[:,None]*(R+L)/2;w=(R-L)/2
        pp,vv=owner.unpack(p),owner.unpack(pt);actual=np.gradient(pp,x,axis=0,edge_order=2)
        want,_,T,skew=rows(t,p[0],pt[0],u,ut)
        cg=np.array([owner.divtrace(t,k,s,pp[i],vv[i],actual[i]) for i,s in enumerate(x)])
        res=actual[0]-owner.unpack(want);res[:4,4]=res[4,:4]=pp[0,:4,4]
        raw=Qraw(t);qt=Qraw(t,1);qn=np.gradient(raw,x,axis=0,edge_order=2)
        bianchi=np.array([owner.divtrace(t,k,s,raw[i],qt[i],qn[i]) for i,s in enumerate(x)])
        return dict(state=np.r_[p.ravel(),pt.ravel(),u,ut],characteristic_state=y.copy(),harmonic=cg+G(t),harmonic_linear=cg,harmonic_quadratic=G(t),source_bianchi=bianchi,boundary=res,boundary_skew=skew,linear_stress=T,normal_jet_defect=actual-owner.unpack(w),outer_incoming=R[-1].copy(),outer_outgoing=L[-1].copy(),outer_field=p[-1].copy(),outer_source=raw[-1].copy())
    y=np.zeros(3*n*m+8,complex);hist={};first=0;start=time.monotonic()
    if file.exists():
        prev=owner.load(file,token);hist={name:list(value) for name,value in prev.items() if name not in ('identity','t','n','k','dt')}
        first=len(hist['state'])-1;y=hist['characteristic_state'][-1].copy()
    for i in range(first,len(clocks)):
        t=clocks[i]
        if not hist or i>first:
            row=observe(t,fix(t,y))
            if not all(np.isfinite(v).all() for v in row.values()):raise ValueError('nonfinite characteristic response')
            for name,value in row.items():hist.setdefault(name,[]).append(value)
            owner.save(file,identity=token,t=clocks,n=x,k=k,dt=dt,**{name:np.array(v) for name,v in hist.items()})
            if i%16==0 or i==steps:owner.progress('characteristic mode '+str(k),i+1-first,len(clocks)-first,start)
        if i==steps:break
        y=step(y,t,dt,fix,rhs)
    if len(hist['state'])!=len(clocks):raise ValueError('incomplete history')
    response=dict(t=clocks,n=x,k=k,**{name:np.array(v) for name,v in hist.items()})
    if zero and np.max(abs(response['state']))!=0:raise ValueError('nonzero zero response')
    diag=consume(data,response,j,zero)
    if zero and any(np.max(abs(v))!=0 for v in diag.values()):raise ValueError('nonzero wall zero diagnostic')
    owner.save(file.with_name('wall_'+file.name),t=clocks,source_sha256=sha(sp),response_sha256=sha(file),**diag)
    print('complete finite characteristic response; outer outgoing, independent jets and wall defects retained',flush=True)


def source_identity(path):
    with np.load(path,allow_pickle=False) as f:return str(f['identity'])


def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser();p.add_argument('--work',type=Path);p.add_argument('--mode',type=int,default=0);p.add_argument('--dt',type=float,default=.001);p.add_argument('--zero',action='store_true');a=p.parse_args()
    if a.work is None:selftest();return
    if not 0<=a.mode<3 or a.dt<=0:p.error('invalid mode/time step')
    run(a.work,a.mode,a.dt,a.zero)

if __name__=='__main__':main()
