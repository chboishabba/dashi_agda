"""Differentiate the actual finite-history quadratic Ricci producer, not Q samples.
Numeric product-rule replay: not directed interval or continuum error bounds.
"""
import argparse,hashlib,json
from pathlib import Path
import numpy as np
import sympy as S
from scipy.interpolate import CubicSpline


def maps():
    t,n,k=S.symbols('t n k',real=True);B=S.sqrt(1+t*t)
    a=t*S.cosh(n)-B*S.sinh(n);c=B*S.cosh(n)-t*S.sinh(n);N=c/B;z=1/a
    H,R,L,Rn,Ln=S.symbols('H R L Rn Ln');x=S.Matrix([H,R,L,Rn,Ln]);W=(R+L)/2;V=(R-L)/2;Wn=(Rn+Ln)/2;Vn=(Rn-Ln)/2
    Wt=N*Vn+(S.diff(N,n)-3*N*c/a)*V-3*N/a*W-N*k*k/a**2*H
    g=S.Matrix([H,N*W,V,S.diff(N,t)*W+N*Wt,S.diff(N,n)*W+N*Wn,Vn])
    b=S.sqrt(1+z*z);D=S.Matrix([[B,B*z/b],[1,b/z]])
    d=D.T*g[1:3,0];dd=D.T*S.Matrix([[g[3],g[4]],[g[4],g[5]]])*D+g[1]*S.Matrix([[t,t*z/b],[t*z/b,t*(z/b)**2+B/b**3]])+g[2]*S.diag(0,-1/(z*z*b))
    A=S.Matrix([H,*d,dd[0,0],dd[0,1],dd[1,1]]).jacobian(x)
    F=S.eye(5)*z;F[0,0]=F[4,4]=z*b;F[0,4]=F[4,0]=-z*z
    return S.lambdify((t,n,k),(A,A.diff(t),A.diff(n),z,S.diff(z,t),S.diff(z,n),F,F.diff(t),F.diff(n)), 'numpy',cse=True)


def fields(history,normal,t,n,kh,fn):
    sp=CubicSpline(normal,history(t),axis=-1);st=CubicSpline(normal,history(t,1),axis=-1)
    def x(s,order):
        v=s(n,order);d=s(n,order+1);return np.stack([v[0],v[1],v[2],d[1],d[2]],axis=1)
    X,Xt,Xn=x(sp,0),x(st,0),x(sp,1)
    out=[]
    for j,k in enumerate(kh):
        A,At,An,*_=fn(t,n,k);out.append([A@X[j],At@X[j]+A@Xt[j],An@X[j]+A@Xn[j]])
    return CubicSpline(kh,np.array(out),axis=0)


def pair_jet(p,q,pd,qd,z,zd,ordered):
    E=np.diag([-1.,1.,1.,1.,1.]);H=p[0];dg=q[1]
    return ordered(pd,q,z)+ordered(p,qd,z)+E*np.trace(H@dg[4])*zd/(2*z*z)


def replay_slice(t,n,history,normal,kh,table,fn,jets,ordered):
    ip=fields(history,normal,t,n,kh,fn);_,_,_,z,zt,zn,F,Ft,Fn=fn(t,n,0.)
    raw=np.zeros((3,5,5),complex);swap=raw.copy();cache={}
    for p,q,w,rp,rq,A,G in table:
        if rp not in cache:cache[rp]=ip(rp)
        if rq not in cache:cache[rq]=ip(rq)
        P=[jets(p,A,*g) for g in cache[rp]];Q=[jets(q,G,*g) for g in cache[rq]]
        raw[0]+=w*ordered(P[0],Q[0],z);swap[0]+=w*ordered(Q[0],P[0],z)
        for i,zd in enumerate((zt,zn),1):
            raw[i]+=w*pair_jet(P[0],Q[0],P[i],Q[i],z,zd,ordered)
            swap[i]+=w*pair_jet(Q[0],P[0],Q[i],P[i],z,zd,ordered)
    B=(raw+swap+raw.transpose(0,2,1)+swap.transpose(0,2,1))/4
    return np.array([F.T@B[0]@F,*[d.T@B[0]@F+F.T@B[i]@F+F.T@B[0]@d for i,d in enumerate((Ft,Fn),1)]])


def controls(fn):
    # Independent direct evaluation of original six-jet geometry, before AD.
    t,n,k=1.023,.042,32.;X=np.array([.2,.3,-.1,.4,-.2]);A,At,An,z,zt,zn,F,Ft,Fn=fn(t,n,k)
    H,R,L,Rn,Ln=X;a=np.sinh(np.arcsinh(t)-n);c=np.cosh(np.arcsinh(t)-n);B=np.sqrt(1+t*t);N=c/B;Nn=-a/B;Nt=N*(a/c-t/B)/B
    W=(R+L)/2;V=(R-L)/2;Wn=(Rn+Ln)/2;Vn=(Rn-Ln)/2;Wt=N*Vn+(Nn-3*N*c/a)*V-3*N/a*W-N*k*k/a**2*H
    g=np.array([H,N*W,V,Nt*W+N*Wt,Nn*W+N*Wn,Vn]);b=np.sqrt(1+1/a**2);D=np.array([[B,B*z/b],[1,b/z]])
    d=D.T@g[1:3];dd=D.T@np.array([[g[3],g[4]],[g[4],g[5]]])@D+g[1]*np.array([[t,t*z/b],[t*z/b,t*(z/b)**2+B/b**3]])+g[2]*np.diag([0.,-1/(z*z*b)])
    np.testing.assert_allclose(A@X,[H,*d,dd[0,0],dd[0,1],dd[1,1]],rtol=1e-12,atol=1e-12)
    eps=1e-5
    for j,ad in enumerate((At,An)):
        v=[t,n,k];v[j]+=eps;hi=fn(*v)[0];v[j]-=2*eps;lo=fn(*v)[0];np.testing.assert_allclose(ad,(hi-lo)/(2*eps),rtol=1e-7,atol=1e-6)
    # Test exact product rule using a complex bilinear test kernel with the
    # same explicit conformal dependence as the original ordered Ricci.
    rng=np.random.default_rng(98);E=np.diag([-1.,1.,1.,1.,1.]);p=[rng.normal(size=(5,5)),rng.normal(size=(5,5,5))];q=[rng.normal(size=(5,5)),rng.normal(size=(5,5,5))];pd=[rng.normal(size=a.shape) for a in p];qd=[rng.normal(size=a.shape) for a in q];zd=.17
    def toy(p,q,z):return p[0]@q[0]-E*np.trace(p[0]@q[1][4])/(2*z)
    out=pair_jet(p,q,pd,qd,z,zd,toy);h=1e-5
    f=lambda x:toy([a+x*b for a,b in zip(p,pd)],[a+x*b for a,b in zip(q,qd)],z+x*zd)
    np.testing.assert_allclose(out,(f(h)-f(-h))/(2*h),rtol=1e-8,atol=1e-8)
    # Synthetic captured cubic history: interpolation and both directional jets.
    ts=np.linspace(1,1.05,5);ns=np.linspace(0,.5,6);ks=np.linspace(0,40,5)
    values=(ts[:,None,None,None]**2+ns[None,None,None,:]**2)*(1+ks[None,None,:,None])*np.array([1.,2.,3.])[None,:,None,None]
    hist=CubicSpline(ts,values,axis=0);ip=fields(hist,ns,t,n,ks,fn);v=ip(15.)
    for j in range(2):
        x=[t,n];x[j]+=eps;hi=fields(hist,ns,*x,ks,fn)(15.)[0];x[j]-=2*eps;lo=fields(hist,ns,*x,ks,fn)(15.)[0];np.testing.assert_allclose(v[j+1],(hi-lo)/(2*eps),rtol=1e-6,atol=1e-4)
    return 6


def replay(source,shared,fn):
    import check_f8_original_retarded_all_sector as owner
    from check_f8_shared_history import digest
    from check_f8_full_pair_source import jets,ordered
    owner.pins()
    with np.load(source,allow_pickle=False) as f:data={k:f[k] for k in f.files}
    with np.load(shared,allow_pickle=False) as f:history={k:f[k] for k in f.files if k not in ('spec','payload_sha256')};saved=str(f['payload_sha256']);spec=json.loads(str(f['spec']))
    cfg=json.loads(str(data['config']));assert str(data['identity'])==owner.identity(cfg);assert saved==digest(history)==cfg['shared_history_digest']
    capture={k:cfg[k] for k in ('K','cells','nh','nodes','end')};assert spec['config']==capture and spec['identity']==owner.identity(capture)
    ts,ns,ks=data['t'],data['n'],data['k'];assert data['Q'].shape==(len(ts),len(ks),len(ns),5,5) and len(ts)==cfg['source_times'] and len(ns)==cfg['normal_cells']+1
    h=CubicSpline(history['clock'],history['states'],axis=0);normal=np.linspace(0,.5,history['states'].shape[-1]);rot=data['rotation'];Q=rot.T@np.diag([0.,1.,-1.])@rot;tables=[owner.kernel_tables(cfg['K'],k,cfg['nodes'],Q) for k in ks];rows=[]
    for i,t in enumerate(ts):
        for j,k in enumerate(ks):
            for l,n in enumerate(ns):
                v,vt,vn=replay_slice(t,n,h,normal,history['kh'],tables[j],fn,jets,ordered);assert np.isfinite([v,vt,vn]).all();res=owner.divtrace(t,k,n,v,vt,vn)
                def enc(a):return dict(real=a.real.tolist(),imag=a.imag.tolist())
                rows.append(dict(t=float(t),k=float(k),n=float(n),Q=enc(v),Qt=enc(vt),Qn=enc(vn),raw_bianchi=enc(res),packet_value_discrepancy=float(np.max(abs(v-data['Q'][i,j,l])))))
    return dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),shared_sha256=hashlib.sha256(shared.read_bytes()).hexdigest(),identity=str(data['identity']),rows=rows,scope='finite captured polynomial history, numerical chain rule; no directed interval, quadrature or continuum bound')


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);p.add_argument('--source',type=Path);p.add_argument('--shared',type=Path);a=p.parse_args()
    if (a.source is None)!=(a.shared is None):p.error('source and shared together')
    fn=maps();out=dict(controls=controls(fn),actual=replay(a.source,a.shared,fn) if a.source else None,source_admission=False,physical_admission=False)
    a.receipt.write_text(json.dumps(out,indent=2)+'\n');print('controls',out['controls'],'actual',out['actual'] is not None,flush=True)
if __name__=='__main__':main()
