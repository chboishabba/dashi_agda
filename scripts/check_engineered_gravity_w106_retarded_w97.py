"""Opt-in finite comparison using the original W97 10+5 outer receiver.
Original Dirichlet owner remains unchanged. Explicit ghost/RK4 comparison;
no claim of discrete uniform stability, physical admission or native Rust.
"""
import argparse, hashlib, json
from pathlib import Path
import numpy as np
from scipy.interpolate import CubicSpline
from check_engineered_gravity_w106_subsidiary_source import blob,sha,maxabs,owner_fixture,geo,divtrace

E=np.diag([-1.,1.,1.,1.,1.]);ii,jj=np.triu_indices(5)
V=np.eye(5);V[:,0]=[1,0,0,0,1];V[:,4]=[1,0,0,0,-1];fi,fj=np.triu_indices(4)
def pack(P):return P[...,ii,jj]
def unpack(x):
    P=np.zeros(x.shape[:-1]+(5,5),complex);P[...,ii,jj]=x;P[...,jj,ii]=x;return P
def free(P):
    q=V.T@(P-E*np.trace(E@P)/2)@V;return q[fi,fj]

class Evolution:
    def __init__(self,owner,k,n,sources):
        self.o=owner;self.k=k;self.n=n;self.dn=n[1]-n[0];self.sources=sources;self.fun=owner.coefficients()
        Z=np.zeros((5,5),complex)
        def matrix(t):return np.column_stack([np.r_[free(unpack(x)),V.T@owner.divtrace(t,k,n[-1],Z,Z,unpack(x))] for x in np.eye(15)])
        M=matrix(1.);np.testing.assert_allclose(M,matrix(1.05),atol=1e-13);np.testing.assert_allclose(np.linalg.det(M),3,atol=1e-12);self.inv=np.linalg.inv(M)
    def fixed(self,y):
        y=y.copy();p,v,m,mv=self.split(y);p[0,:4,4]=p[0,4,:4]=v[0,:4,4]=v[0,4,:4]=0
        return self.join(p,v,m,mv)
    def split(self,y):
        z=len(self.n)*15;return unpack(y[:z].reshape(-1,15)),unpack(y[z:2*z].reshape(-1,15)),y[2*z:2*z+4],y[2*z+4:]
    def join(self,p,v,m,mv):return np.r_[pack(p).ravel(),pack(v).ravel(),m,mv]
    def rhs(self,t,y,diagnostic=False):
        o,k,n,dn=self.o,self.k,self.n,self.dn;p,v,m,mv=self.split(self.fixed(y));Q,C,R,G=self.sources(t)
        want,macc,T,skew=o.boundary(t,k,p[0],v[0],m,mv,C,R);want[4,4]-=2*G[0,4]
        N=o.geo(t,n[-1])[2];Z=np.zeros((5,5),complex)
        outer=unpack(self.inv@np.r_[-free(v[-1]/N),-V.T@(o.divtrace(t,k,n[-1],p[-1],v[-1],Z)+G[-1])])
        pn=np.zeros_like(p);pnn=np.zeros_like(p);pn[1:-1]=(p[2:]-p[:-2])/(2*dn);pnn[1:-1]=(p[2:]-2*p[1:-1]+p[:-2])/dn**2
        pn[0]=want;pn[-1]=outer;pnn[0]=2*(p[1]-p[0]-dn*want)/dn**2;pnn[-1]=2*(p[-2]-p[-1]+dn*outer)/dn**2
        acc=np.zeros_like(p)
        for i,x in enumerate(n):
            a,c,N,Nn,_=o.geo(t,x);Bt,B1,B2,B3,U=self.fun(t,x)
            acc[i]=unpack(N*N*(pack(pnn[i])+(Nn/N-3*c/a)*pack(pn[i])-k*k/a**2*pack(p[i]))+Bt@pack(v[i])+(1j*k/t*B3+U)@pack(p[i])-2*N*N*pack(Q[i]))
        acc[0,:4,4]=acc[0,4,:4]=0
        out=self.join(v,acc,mv,macc)
        if not diagnostic:return out
        actual=np.gradient(p,n,axis=0,edge_order=2);cg=np.array([o.divtrace(t,k,x,p[i],v[i],actual[i])+G[i] for i,x in enumerate(n)])
        ri=actual[0]-want;ri[:4,4]=ri[4,:4]=p[0,:4,4]
        return out,dict(harmonic=cg,inner=ri,skew=skew,outer_free=free(v[-1]/o.geo(t,n[-1])[2]+actual[-1]),outer_imposed_harmonic=o.divtrace(t,k,n[-1],p[-1],v[-1],outer)+G[-1],outer_imposed_free=free(v[-1]/o.geo(t,n[-1])[2]+outer))
    def step(self,t,y,dt):
        a=self.rhs(t,y);b=self.rhs(t+dt/2,self.fixed(y+dt*a/2));c=self.rhs(t+dt/2,self.fixed(y+dt*b/2));d=self.rhs(t+dt,self.fixed(y+dt*c))
        out=self.fixed(y+dt*(a+2*b+2*c+d)/6);assert np.isfinite(out).all();return out


def atomic(path,**a):
    tmp=path.with_suffix('.tmp')
    with tmp.open('wb') as f:np.savez_compressed(f,**a)
    tmp.replace(path)

def replay(src,out,mode,requested):
    import check_f8_original_retarded_all_sector as o
    assert blob(Path(o.__file__))=='02de72db39ea27abb598d0f586399f9d1ce3e839';o.pins();pin=sha(src)
    with np.load(src,allow_pickle=False) as f:d={k:f[k] for k in f.files}
    cfg=json.loads(str(d['config']));assert str(d['identity'])==o.identity(cfg);ts,n,ks=d['t'],d['n'],d['k'];assert len(ts)==cfg['source_times'] and len(n)==cfg['normal_cells']+1 and len(n)>=3 and n[0]==0 and np.allclose(np.diff(n),n[1]-n[0]);assert 0<=mode<len(ks) and n[-1]==.125 and np.all(np.diff(ts)>0) and src!=out
    out.parent.mkdir(parents=True,exist_ok=True)
    shape=(len(ts),len(ks));k=float(ks[mode]);names=('Q_reduced','C','R','gauge_quadratic')
    for name,sh in zip(names,(shape+(len(n),5,5),shape+(4,4),shape+(4,),shape+(len(n),5))):assert d[name].shape==sh and np.isfinite(d[name]).all()
    spl=[CubicSpline(ts,d[key][:,mode],axis=0) for key in names];ev=Evolution(o,k,n,lambda t:[s(t) for s in spl]);steps=int(np.ceil((ts[-1]-ts[0])/min(requested,.1*ev.dn,.1/(1+k))));times=np.linspace(ts[0],ts[-1],steps+1);dt=times[1]-times[0]
    token=json.dumps(dict(source_sha256=pin,identity=str(d['identity']),checker_sha256=sha(__file__),mode=mode,steps=steps,closure='W97-free-zero'),sort_keys=True)
    y=np.zeros(2*len(n)*15+8,complex);rows={};start=0
    if out.exists():
        with np.load(out,allow_pickle=False) as f:
            assert str(f['token'])==token;start=len(f['state']);assert 0<start<=len(times) and np.array_equal(f['t'],times[:start]);rows={key:list(f[key]) for key in f.files if key not in ('token','t','n','k')};assert set(rows)=={'state','harmonic','inner','skew','outer_free','outer_imposed_harmonic','outer_imposed_free'} and all(len(v)==start and np.isfinite(v).all() for v in rows.values());assert np.array_equal(f['n'],n) and float(f['k'])==k;y=rows['state'][-1];assert y.shape==(2*len(n)*15+8,)
    for i in range(start,len(times)):
        if i:y=ev.step(times[i-1],y,dt)
        _,r=ev.rhs(times[i],y,True);r['state']=y.copy();assert all(np.isfinite(x).all() for x in r.values());assert sha(src)==pin
        for key,v in r.items():rows.setdefault(key,[]).append(v)
        atomic(out,token=token,t=times[:i+1],n=n,k=k,**{key:np.array(x) for key,x in rows.items()})
    print('W97 finite comparison complete; max independent harmonic',maxabs(rows['harmonic']),'physical_admission=False',flush=True)

def fixture(owner):
    # Exact manufactured TT solutions, not original physical source packets.
    # Second case deliberately has nonzero outer metric, excluding Dirichlet.
    k=3.;d=.125;T=np.diag([0.,1.,-1.,0.,0.]);results={}
    for case in ('zero_outer','nonzero_outer'):
        errors=[];outer=[]
        for cells in (8,16,32):
            n=np.linspace(0,d,cells+1);x=n/d
            def jets(t):
                u=t-1
                if case=='zero_outer':
                    f=x*x*(1-x)**2;fn=(2*x-6*x*x+4*x**3)/d;fnn=(2-12*x+12*x*x)/d**2
                    return u*u*f,2*u*f,2*f,u*u*fn,u*u*fnn
                _,_,N,Nt,_,B=geo(t,d);Ntt=3*t*np.sinh(d)/B**5
                b=-3*u*u/N;bt=-6*u/N+3*u*u*Nt/N**2;btt=-6/N+12*u*Nt/N**2+3*u*u*Ntt/N**2-6*u*u*Nt*Nt/N**3
                f=d*(x**4-1)/4
                return u**3+b*f,3*u*u+bt*f,6*u+btt*f,b*x**3,3*b*x*x/d
            def source(t):
                a,c,N,Nt,Nn,_=geo(t,n);f,ft,ftt,fn,fnn=jets(t)
                Q=(N*N*(fnn+(Nn/N-3*c/a)*fn-k*k/a**2*f)+(Nt/N-3*N/a)*ft-ftt)/(2*N*N)
                return Q[:,None,None]*T,np.zeros((4,4)),np.zeros(4),np.zeros((len(n),5))
            ev=Evolution(owner,k,n,source);y=np.zeros(2*len(n)*15+8,complex);steps=int(np.ceil(.05/(.1*ev.dn)));dt=.05/steps
            for i in range(steps):y=ev.step(1+i*dt,y,dt)
            p,_,_,_=ev.split(y);errors.append(maxabs(p-jets(1.05)[0][:,None,None]*T));outer.append(maxabs(p[-1]));_,r=ev.rhs(1.05,y,True);assert maxabs(r['outer_imposed_harmonic'])+maxabs(r['outer_imposed_free'])<1e-12
        assert errors[2]<errors[1]<errors[0]
        if case=='nonzero_outer':assert abs(outer[-1]-.05**3)<errors[-1]+1e-14 and outer[-1]>.5*.05**3
        results[case]=dict(metric_errors=errors,outer_metric=outer)
    return results


def main():
    p=argparse.ArgumentParser();p.add_argument('--source',type=Path);p.add_argument('--output',type=Path);p.add_argument('--selftest',action='store_true');p.add_argument('--mode',type=int,default=0);p.add_argument('--dt',type=float,default=.001);a=p.parse_args()
    if a.selftest:
        import check_f8_original_retarded_all_sector as o
        assert blob(Path(o.__file__))=='02de72db39ea27abb598d0f586399f9d1ce3e839';o.pins();print(json.dumps(fixture(o),indent=2));return
    if not a.source or not a.output or a.dt<=0:p.error('source/output and positive dt required')
    replay(a.source.resolve(),a.output.resolve(),a.mode,a.dt)
if __name__=='__main__':main()
