"""W13.1 shared observer on literal G3/G4 captured metric histories.
Finite interpolated comparator, not validated PDE or causal containment.
"""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp


def geometry(g,d,dd):
    I=np.linalg.inv(g)
    L=(d.swapaxes(0,1)+d.swapaxes(0,2)-d)/2
    G=np.einsum('ab,bij->aij',I,L)
    di=-np.einsum('ab,kbc,cd->kad',I,d,I)
    dl=(dd.swapaxes(1,2)+dd.swapaxes(1,3)-dd)/2
    dg=np.einsum('kab,bij->kaij',di,L)+np.einsum('ab,kbij->kaij',I,dl)
    # R^a_bij = d_i G^a_jb - d_j G^a_ib + G^a_ic G^c_jb - G^a_jc G^c_ib
    R=dg.transpose(1,3,0,2)-dg.transpose(1,3,2,0)
    R+=np.einsum('aic,cjb->abij',G,G)-np.einsum('ajc,cib->abij',G,G)
    Ric=np.einsum('abaj->bj',R)
    E=Ric-g*np.sum(I*Ric)/2
    return I,G,np.einsum('ab,bcij->acij',g,R),E,np.einsum('ij,aij->a',I,L)


class History:
    """One polynomial metric, all derivative readouts from that same metric."""
    def __init__(self,t,g,v,dx):
        self.t=np.asarray(t);self.dx=dx
        assert len(t)>=2 and np.all(np.diff(t)>0) and dx>0
        assert g.shape==v.shape and g.shape[1:4]==(5,5,5) and len(g)==len(t)
        self.g=g;self.v=v;self.dim=g.shape[-1]
        assert self.dim in (4,5) and np.isfinite(g).all() and np.isfinite(v).all()
        self.inv=np.linalg.inv(np.vander(np.arange(-2,3,dtype=float),5,increasing=True))

    def jet(self,t,x):
        if np.max(abs(x[:3]))>self.dx or t<self.t[0]-1e-13 or t>self.t[-1]+1e-13:
            raise ValueError('receiver left declared interpolation tube')
        j=np.clip(np.searchsorted(self.t,t,side='right')-1,0,len(self.t)-2)
        h=self.t[j+1]-self.t[j];u=np.clip((t-self.t[j])/h,0,1)
        a,b=self.g[j],self.g[j+1];c,d=h*self.v[j],h*self.v[j+1]
        P=[a,c,3*(b-a)-2*c-d,2*(a-b)+c+d]
        tw=[sum(P[k]*u**k for k in range(4)),sum(k*P[k]*u**(k-1) for k in range(1,4))/h,(2*P[2]+6*u*P[3])/h**2]
        w=[]
        for r in x[:3]/self.dx:
            w.append(np.array([[1,r,r*r,r**3,r**4],[0,1,2*r,3*r*r,4*r**3],[0,0,2,6*r,12*r*r]])@self.inv/np.array([1,self.dx,self.dx**2])[:,None])
        def read(indices):
            c=np.bincount(indices,minlength=self.dim)
            if self.dim==5 and c[4]:return np.zeros((5,5))
            return np.einsum('i,j,k,ijkab->ab',w[0][c[1]],w[1][c[2]],w[2][c[3]],tw[c[0]])
        return read([]),np.array([read([i]) for i in range(self.dim)]),np.array([[read([i,j]) for j in range(self.dim)] for i in range(self.dim)])


def frame(g):
    I=np.linalg.inv(g);N=-I[:,0]/np.sqrt(-I[0,0]);L=np.linalg.cholesky(g[1:,1:])
    F=np.zeros_like(g);F[:,0]=N;F[1:,1:]=np.linalg.inv(L.T)
    assert np.max(abs(F.T@g@F-np.diag([-1]+[1]*(len(g)-1))))<1e-10
    return F


def path(hist,null=False,sign=0):
    n=hist.dim;t0,t1=hist.t[[0,-1]];g=hist.jet(t0,np.zeros(n-1))[0];F=frame(g)
    if n==5:
        # Horizontal spatial unit direction from the same KK metric.
        b2=g[-1,-1];A=g[:-1,-1]/b2;H=g[:-1,:-1]-b2*np.outer(A,A)
        f=frame(H);u=f[:,0]+(.35 if not null else 1.)*f[:,1]
        if not null:u/=np.sqrt(1-.35**2)
        if sign:
            if null:raise ValueError('null fixture uses zero fibre momentum')
            u*=np.sqrt(1+.25/b2)
        p_y=.5*sign;V=np.r_[u,p_y/b2-A@u]
    else:
        V=F[:,0]+(1. if null else 0.)*F[:,1]
    if not null:
        # Boost the initial frame to the receiver's own unit tangent.
        w=np.linalg.solve(F,V);boost=np.eye(n);boost[0,0]=w[0];boost[0,1:]=boost[1:,0]=w[1:]
        boost[1:,1:]+=np.outer(w[1:],w[1:])/(1+w[0]);F=F@boost
        assert np.max(abs(F[:,0]-V))<1e-10
    y0=np.r_[np.zeros(n-1),V,0.,F.ravel()]
    def rhs(t,y):
        x=y[:n-1];v=y[n-1:2*n-1];F=y[2*n:].reshape(n,n)
        g,d,dd=hist.jet(t,x);I,G,R,E,C=geometry(g,d,dd)
        if v[0]<=0:raise ValueError('nonfuture tangent')
        B=-np.einsum('aij,i->aj',G,v)/v[0]
        return np.r_[v[1:]/v[0],B@v,1/v[0],(B@F).ravel()]
    sol=solve_ivp(rhs,(t0,t1),y0,rtol=2e-10,atol=2e-12,max_step=(t1-t0)/4)
    if not sol.success:raise ValueError(sol.message)
    y=sol.y[:,-1];x=y[:n-1];v=y[n-1:2*n-1];F=y[2*n:].reshape(n,n)
    g,d,dd=hist.jet(t1,x);I,G,R,E,C=geometry(g,d,dd)
    norm=float(v@g@v);ferr=float(np.max(abs(F.T@g@F-np.diag([-1]+[1]*(n-1)))))
    assert abs(norm+(not null))<1e-7 and ferr<1e-7
    back=solve_ivp(rhs,(t1,t0),y,rtol=2e-10,atol=2e-12,max_step=(t1-t0)/4)
    assert back.success and np.max(abs(back.y[:,-1]-y0))<1e-7
    # Timelike frame is comoving; null frame is a transported reference frame.
    tidal=np.einsum('abcd,a,bi,c,dj->ij',R,F[:,0],F[:,1:],F[:,0],F[:,1:])
    out=dict(position=x.tolist(),proper_time=None if null else float(y[2*n-1]),affine_parameter=float(y[2*n-1]),norm=norm,frame_error=ferr,reverse_error=float(np.max(abs(back.y[:,-1]-y0))),parallel_frame_electric=tidal.tolist())
    out.update(path_clocks=sol.t.tolist(),path_states=sol.y.T.tolist())
    if n==5:
        b2=g[-1,-1];A=g[:-1,-1]/b2;H=g[:-1,:-1]-b2*np.outer(A,A);p=float(g[-1]@v)
        assert abs(p-.5*sign)<1e-7
        assert abs(v[:-1]@H@v[:-1]-(norm-p*p/b2))<1e-9
        out.update(fibre_momentum=p,horizontal_norm=float(v[:-1]@H@v[:-1]),fibre_velocity=float(p/b2-A@v[:-1]))
    return out


def selftest():
    # Exact flat fixture and analytic Bianchi I curvature jets.
    for n in (4,5):
        g=np.diag([-1.]+[1.]*(n-1));d=np.zeros((n,n,n));dd=np.zeros((n,n,n,n))
        assert np.max(abs(geometry(g,d,dd)[2]))==0
        d[0,1,1]=2.;dd[0,0,1,1]=4.
        I,G,R,E,C=geometry(g,d,dd);assert abs(R[0,1,0,1]+1)<1e-14
        a=np.broadcast_to(g,(2,5,5,5,n,n)).copy();hist=History([0,.01],a,np.zeros_like(a),.1)
        for null,sign in ((False,0),(True,0))+(((False,1),(False,-1)) if n==5 else ()):
            p=path(hist,null,sign);assert np.max(np.abs(p['parallel_frame_electric']))<1e-10
    print('PASS common metric jets, curvature sign, timelike/null paths, signed KK inverse and reverse flow',flush=True)


def run_original(lane,n,R,steps,dt,output):
    from run_engineered_gravity_global_seed_evolution import packet3,packet4,g3,g4
    pins={
        'check_engineered_gravity_g3_harmonic.py':'bf65d5c68b27dce4f132f396dc86fc3122f7f489',
        'check_hopf369_br283_284_g4_coupled.py':'85199c26d74a2a6b280ff72c4b56de7eacf4149f',
        'run_engineered_gravity_global_seed_evolution.py':'87e92d4e30a80b200a9650427433744563b781ed',
        'check_engineered_gravity_global_seed_enclosure.py':'0a72cf0a940540c94b09623f17fece1092e17e8b',
        'check_hopf369_br240_metric_history.py':'b2a2b9e7e2edc00f9643d0e7247f1829436a93d7',
        'check_hopf369_br280_g4_york.py':'337567e5b8857423f2a09a2ae55e03aca9c986e3',
        'check_hopf369_br230_233_dynamic_cut.py':'b01435a67ac60b0499b13bd8b5d643fc5b12e8fd',
    }
    for name,expected in pins.items():
        raw=Path(__file__).with_name(name).read_bytes()
        actual=hashlib.sha1(b'blob '+str(len(raw)).encode()+bytes([0])+raw).hexdigest()
        if actual!=expected:raise ValueError(('source pin mismatch',name,actual,expected))
    times=[];gs=[];vs=[];accs=[];us=[];res=[];mid=n//2;sl=(slice(mid-2,mid+3),)*3
    def observe(t,g,v,a,U=None):
        times.append(float(t));gs.append(g[sl].copy());vs.append(v[sl].copy());accs.append(a[sl].copy())
        if U is not None:us.append(U[sl].copy())
        dx=2*R/(n-1);q=g[mid,mid,mid];dim=len(q);d=np.zeros((dim,dim,dim));dd=np.zeros((dim,dim,dim,dim));d[0]=v[mid,mid,mid];dd[0,0]=a[mid,mid,mid]
        def at(A,i,j=0,k=0):return A[mid+i,mid+j,mid+k]
        for i in range(3):
            p=np.eye(3,dtype=int)[i];d[i+1]=(at(g,*p)-at(g,*(-p)))/(2*dx);dd[0,i+1]=dd[i+1,0]=(at(v,*p)-at(v,*(-p)))/(2*dx)
            stride=2 if lane=='G3' else 1
            dd[i+1,i+1]=(at(g,*(stride*p))-2*q+at(g,*(-stride*p)))/(stride*dx)**2
            for j in range(i):
                s=np.eye(3,dtype=int)[j];dd[i+1,j+1]=dd[j+1,i+1]=(at(g,*(p+s))-at(g,*(p-s))-at(g,*(-p+s))+at(g,*(-p-s)))/(4*dx**2)
        I,G,curv,E,C=geometry(q,d,dd);T=np.zeros_like(q);kap=1.
        if U is not None:T=g4.matter(q[None],U[mid,mid,mid][None])[0][0];kap=g4.src.KAP
        defect=E-kap*T;normal=frame(q)[:,0];en=normal@defect
        res.append(dict(time=float(t),harmonic=C.tolist(),einstein=defect.tolist(),hamiltonian=float(2*en@normal),momentum=(-en[1:]).tolist(),stress=T.tolist(),central_metric=q.tolist()))
        print('captured',lane,'clock',t,'Hamiltonian',res[-1]['hamiltonian'],flush=True)
    if lane=='G3':g3.run(n,R=R,end=steps*dt,div=8,initial_data=packet3,observer=observe)
    else:g4.run(n,steps,dt,initial_data=lambda n:packet4(n,R),observer=observe)
    hist=History(times,np.array(gs),np.array(vs),2*R/(n-1))
    paths={k:path(hist,*args) for k,args in [('timelike',(False,0)),('null',(True,0))]+([('positive_fibre',(False,1)),('negative_fibre',(False,-1))] if lane=='G3' else [])}
    output.parent.mkdir(parents=True,exist_ok=True)
    data=dict(t=times,g=gs,v=vs,a=accs,dx=hist.dx)
    if us:data['U']=us
    np.savez_compressed(output.with_suffix('.npz'),**data)
    owner=g3 if lane=='G3' else g4
    digest=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
    result=dict(lane=lane,n=n,R=R,source_git_blobs=pins,requested_dt=dt,clocks=times,owner_sha256=digest(owner.__file__),receiver_sha256=digest(__file__),history_sha256=digest(output.with_suffix('.npz')),constraints=res,receivers=paths,scope='finite original-owner comparison, polynomial interpolation tube only; no continuum, boundary or physical certification')
    output.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--lane',choices=('G3','G4'));p.add_argument('--n',type=int,default=9);p.add_argument('--R',type=float,default=.25);p.add_argument('--steps',type=int,default=2);p.add_argument('--dt',type=float,default=.002);p.add_argument('--output',type=Path);a=p.parse_args()
    if a.lane:
        if not a.output or a.output.suffix!='.json' or a.n<9 or a.n%2==0 or a.R<=0 or a.steps<1 or a.dt<=0 or a.steps*a.dt>=2*a.R/(a.n-1)/4:p.error('need output, odd n>=9, positive small slab')
        run_original(a.lane,a.n,a.R,a.steps,a.dt,a.output)
    else:selftest()
