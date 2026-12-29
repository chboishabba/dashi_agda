"""Actual original F8 bulk-only capture; never a full wall/controller source packet."""
import argparse, hashlib, inspect, json, math
from fractions import Fraction as F
from pathlib import Path
from types import SimpleNamespace
import numpy as np
from scipy.interpolate import CubicSpline


def blob(p):
    b=Path(p).read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()


def history(ch,K,cells,nh,end):
    src=inspect.getsource(ch.evolve)
    needle='return mass,flux,h[:,0].copy(),W[:,0].copy(),np.max(abs(h[:,-1]))'
    assert src.count(needle)==1
    clocks=[];states=[]
    def observe(t,y):clocks.append(float(t));states.append(y.copy())
    env=dict(vars(ch),_capture_original_state=observe)
    exec(compile(src.replace(needle,'_capture_original_state(t,y)\n        '+needle),ch.__file__+':readonly-capture','exec'),env)
    kh=K*(1-np.cos(np.linspace(0,np.pi,nh)))/2
    t,_,_,h,ht,_=env['evolve'](kh,np.ones(nh),cells,end)
    states=np.array(states);assert np.allclose(clocks,t,rtol=0,atol=8*np.finfo(float).eps)
    np.testing.assert_array_equal(states[:,0,:,0],h)
    np.testing.assert_array_equal((states[:,1,:,0]+states[:,2,:,0])/2,ht)
    return SimpleNamespace(kh=kh),t,states


def bulk_only(o,t,n,interp,table):
    raw=np.zeros((5,5),complex);swap=raw.copy();negative=raw.copy()
    gauge=np.zeros(5,complex);ggrad=np.zeros((5,5),complex)
    a,_,_,_,_=o.geo(t,n);z=1/a;B=np.sqrt(1+z*z);cache={}
    def jet_at(r):
        if r not in cache:cache[r]=o.transform(t,n,interp(r))[1]
        return cache[r]
    for p,q,w,rp,rq,A,G in table:
        gp=jet_at(rp);gq=jet_at(rq)
        P,Q=o.jets(p,A,*gp),o.jets(q,G,*gq)
        raw+=w*o.ordered(P,Q,z);swap+=w*o.ordered(Q,P,z)
        negative+=w*o.ordered(o.jets(-p,A,*gp),o.jets(-q,G,*gq),z)
        v,s=o.ordered_gauge(P,Q,z);u,h=o.ordered_gauge(Q,P,z)
        gauge+=w*(v+u)/2;ggrad+=w*(s+h)/2
    E=np.diag([-1.,1.,1.,1.,1.]);L=np.eye(5)*z
    L[0,0]=L[4,4]=z*B;L[0,4]=L[4,0]=-z*z
    np.testing.assert_allclose(L.T@(E/z**2)@L,E,rtol=1e-12,atol=1e-12)
    sym=(raw+swap+raw.T+swap.T)/4
    return L.T@sym@L,raw,swap,negative,L.T@gauge,L.T@ggrad@L


def derivative_weights(ts):
    import sympy as S
    x=[S.Rational(float(t)) for t in ts];N=len(x);assert N>=4
    h=[b-a for a,b in zip(x,x[1:])];A=S.zeros(N);B=S.zeros(N)
    A[0,0]=-h[1];A[0,1]=h[0]+h[1];A[0,2]=-h[0]
    A[-1,-3]=-h[-1];A[-1,-2]=h[-2]+h[-1];A[-1,-1]=-h[-2]
    for i in range(1,N-1):
        a,b=h[i-1:i+1];A[i,i-1]=a;A[i,i]=2*(a+b);A[i,i+1]=b
        B[i,i-1]=6/a;B[i,i]=-6/a-6/b;B[i,i+1]=6/b
    D=S.zeros(1,N);D[0,0]=-1/h[0];D[0,1]=1/h[0]
    M=A.inv()*B;D-=h[0]*(2*M[0,:]+M[1,:])/6
    w=[F(int(q.p),int(q.q)) for q in D];assert sum(w)==0
    for degree in range(4):
        assert sum(a*(F(float(t))-F(float(ts[0])))**degree for a,t in zip(w,ts))==int(degree==1)
    return w


def exact_corner(ts,V,Q):
    w=derivative_weights(ts)
    assert np.count_nonzero(Q[0])==0 and np.count_nonzero(V[0])==0
    a=np.asarray(V);out=[]
    for n in (0,a.shape[1]-1):
        row=[]
        for j in range(5):
            vals=[sum((c*F(float(x)) for c,x in zip(w,part[:,n,j])),F(0)) for part in (a.real,a.imag)]
            row.append(dict(real=str(vals[0]),imag=str(vals[1]),abs=float(math.hypot(*map(float,vals))),nonzero=any(vals)))
        out.append(row)
    return dict(inner=out[0],outer=out[1],outer_smooth_zero_state_refused=any(a['nonzero'] for a in out[1]),inner_normal_time_refused=out[0][4]['nonzero'])


def diag(o,t,k,n,V,Vt,Vn):
    a,c,N,Nn,Nt=o.geo(t,n);h=1/a;kn=-c/a;k0=Nn/N
    C=np.zeros((5,5,5));C[0,4,0]=C[0,0,4]=k0
    for j in range(1,4):
        C[j,0,j]=C[j,j,0]=h;C[j,4,j]=-kn;C[j,j,4]=kn
    D=np.zeros((5,5),complex);D[0]=Vt/N;D[3]=1j*k/a*V;D[4]=Vn
    D-=np.array([c.T@V for c in C]);return (D+D.T)/2


def capture(ch,o,config,output,reference=None):
    K,cells,nh,nodes,end,nt,nn,k=[config[q] for q in ('K','cells','nh','nodes','end','source_times','normal_cells','mode_k')]
    H,clock,states=history(ch,K,cells,nh,end);hist=CubicSpline(clock,states,axis=0)
    z=np.asarray(config['direction'],float);z=z/np.linalg.norm(z)
    a=np.eye(3)[np.argmin(abs(z))];x=np.cross(z,a);x/=np.linalg.norm(x);rot=np.column_stack((x,np.cross(z,x),z));Q=rot.T@np.diag([0.,1.,-1.])@rot
    table=o.kernel_tables(K,k,nodes,Q);ts=np.linspace(1,end,nt);ns=np.linspace(0,1/8,nn+1)
    names=('Q','raw','swap','negative','gauge_quadratic','gauge_gradient');rows={key:[] for key in names};defects=[];references=0
    for t in ts:
        rr={key:[] for key in names};dd=[]
        for n in ns:
            interp,d=o.bulk_jets(H,hist,t,n);vs=bulk_only(o,t,n,interp,table)
            if reference and n>0 and (n==ns[-1] or n==ns[1]):
                for x,y in zip(vs,reference(t,n,interp,table)[:6]):np.testing.assert_array_equal(x,y)
                references+=1
            for key,v in zip(names,vs):rr[key].append(v)
            dd.append(d)
        for key in names:rows[key].append(rr[key])
        defects.append(dd)
    arrays={key:np.array(v) for key,v in rows.items()};arrays['Q_reduced']=arrays['Q']-arrays['gauge_gradient'];arrays['jet_defect']=np.array(defects)
    assert all(np.isfinite(v).all() for v in arrays.values()) and np.max(abs(arrays['Q']))>0
    V=arrays['gauge_quadratic'];S=arrays['gauge_gradient'];vt=CubicSpline(ts,V,axis=0)(ts,1);vn=CubicSpline(ns,V,axis=1)(ns,1)
    gap=np.array([[diag(o,t,k,n,V[i,l],vt[i,l],vn[i,l])-S[i,l] for l,n in enumerate(ns)] for i,t in enumerate(ts)])
    corner=exact_corner(ts,V,arrays['Q_reduced']);maximum=lambda a:float(np.max(abs(a)))
    out=dict(config=config,history_clocks=len(clock),pairs=len(table),reference_rows=references,raw_max=maximum(arrays['Q']),reduced_max=maximum(arrays['Q_reduced']),gauge_max=maximum(V),gauge_contact_runtime_max=maximum(gap),contact_t_max=maximum(arrays['jet_defect'][:,:,0]),contact_n_max=maximum(arrays['jet_defect'][:,:,1]),outer_gauge_max=maximum(V[:,-1]),outer_raw_max=maximum(arrays['Q'][:,-1]),outer_corner_velocity_max=max(v['abs'] for v in corner['outer']),inner_normal_corner_velocity=corner['inner'][4]['abs'],corners=corner,source_admission=False,physical_admission=False,scope='actual original finite characteristic and bulk pair capture ONLY; no original wall/controller packet; runtime spline corner diagnostic')
    output.mkdir(parents=True,exist_ok=True);p=output/'bulk-only.npz'
    with p.with_suffix('.tmp').open('wb') as f:np.savez_compressed(f,t=ts,n=ns,k=np.array([k]),rotation=rot,clock=clock,states=states,kh=H.kh,config=json.dumps(config,sort_keys=True),scope='bulk-only; not W96 source.npz',**arrays)
    p.with_suffix('.tmp').replace(p);out['bulk_sha256']=hashlib.sha256(p.read_bytes()).hexdigest();(output/'diagnostic.json').write_text(json.dumps(out,indent=2)+'\n');return out


def main():
    p=argparse.ArgumentParser();p.add_argument('--work',type=Path,required=True);p.add_argument('--cells',type=int,default=128);p.add_argument('--source-times',type=int,default=5);a=p.parse_args();assert a.cells>=4 and a.source_times>=4
    import check_f8_original_retarded_all_sector as owner
    import check_f8_characteristic_history as ch
    from check_f8_actual_pair_sample import transform
    from check_f8_full_pair_source import jets,ordered
    from check_f8_quadratic_relative_harmonic import ordered_gauge
    assert blob(owner.__file__)=='02de72db39ea27abb598d0f586399f9d1ce3e839';owner.pins()
    o=SimpleNamespace(geo=owner.geo,bulk_jets=owner.bulk_jets,kernel_tables=owner.kernel_tables,transform=transform,jets=jets,ordered=ordered,ordered_gauge=ordered_gauge)
    config=dict(K=40.,cells=a.cells,nh=6,nodes=2,end=1.05,source_times=a.source_times,normal_cells=8,mode_k=32.,direction=[1.,2.,3.])
    print(json.dumps(capture(ch,o,config,a.work,owner.source_at),indent=2),flush=True)
if __name__=='__main__':main()
