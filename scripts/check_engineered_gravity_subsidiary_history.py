"""W86 native G3/G4 constraint-to-subsidiary consumer; actual histories optional.
No physical boundary, evolution or continuum certification.
"""
import argparse, hashlib, json
from pathlib import Path
import numpy as np


def packet(g,d,dd,E,T,kap,F):
    """Coordinate metric 2-jet and independently supplied Einstein/stress.
    F is the original orthonormal frame (columns: future normal, spatial triad).
    All derivatives use this same jet; no enforcement of C or reduced residual.
    """
    I=np.linalg.inv(g); L=(d.swapaxes(0,1)+d.swapaxes(0,2)-d)/2
    G=np.einsum('ab,bij->aij',I,L)
    di=-np.einsum('ab,kbc,cd->kad',I,d,I)
    dl=(dd.swapaxes(1,2)+dd.swapaxes(1,3)-dd)/2
    C=np.einsum('ij,aij->a',I,L)
    dc=np.einsum('kij,aij->ka',di,L)+np.einsum('ij,kaij->ka',I,dl)
    D=dc-np.einsum('aij,a->ij',G,C)
    eta=F.T@g@F; n=len(g); assert np.max(abs(eta-np.diag([-1]+[1]*(n-1))))<1e-9
    ef=F.T@(E-kap*T)@F; df=F.T@D@F
    B=(df+df.T)/2-eta*np.sum(eta*df)/2; S=ef-B
    # Normal derivative recovered from true constraints, tangential derivatives
    # and retained reduced residual. Keep separately the zero-residual prediction.
    recovered=np.r_[2*(ef[0,0]-S[0,0])-np.trace(df[1:,1:]),2*(ef[0,1:]-S[0,1:])-df[1:,0]]
    zero_reduced=np.r_[2*ef[0,0]-np.trace(df[1:,1:]),2*ef[0,1:]-df[1:,0]]
    np.testing.assert_allclose(recovered,df[0],rtol=1e-9,atol=1e-10)
    return dict(harmonic=C.tolist(),covariant_derivative_frame=df.tolist(),einstein_frame=ef.tolist(),reduced_einstein_frame=S.tolist(),normal_derivative=df[0].tolist(),normal_from_constraints=recovered.tolist(),normal_if_reduced_exact=zero_reduced.tolist(),tangential_trace=float(np.trace(df[1:,1:])))


def selftest():
    # Independent analytic g=-dt²+exp(2t) dx²+dy²+... at t=0.
    for n in (4,5):
        g=np.diag([-1.]+[1.]*(n-1));d=np.zeros((n,n,n));dd=np.zeros((n,n,n,n));d[0,1,1]=2;dd[0,0,1,1]=4
        E=np.diag([0.,0.]+[-1.]*(n-2));T=np.zeros_like(g);F=np.eye(n)
        a=packet(g,d,dd,E,T,1.,F)
        assert a['harmonic']==[-1.]+[0.]*(n-1)
        expect=np.zeros_like(g);expect[1,1]=1
        np.testing.assert_allclose(a['covariant_derivative_frame'],expect,atol=1e-14)
        assert a['normal_derivative']==[0.]*n and a['normal_if_reduced_exact'][0]==-1
        # Independent source defect: same metric and changed stress do not erase C.
        T[0,0]=3; b=packet(g,d,dd,E,T,2.,F)
        assert b['normal_derivative']==[0.]*n and b['normal_if_reduced_exact'][0]==-13
    return 4


def raw_jet(g,v,a,dx,lane):
    """Literal original W13.1 central stencil, not interpolated acceleration."""
    q=g[2,2,2];n=len(q);d=np.zeros((n,n,n));dd=np.zeros((n,n,n,n));d[0]=v[2,2,2];dd[0,0]=a[2,2,2]
    def at(A,p):return A[tuple(2+p)]
    for i in range(3):
        p=np.eye(3,dtype=int)[i];d[i+1]=(at(g,p)-at(g,-p))/(2*dx);dd[0,i+1]=dd[i+1,0]=(at(v,p)-at(v,-p))/(2*dx)
        stride=2 if lane=='G3' else 1
        dd[i+1,i+1]=(at(g,stride*p)-2*q+at(g,-stride*p))/(stride*dx)**2
        for j in range(i):
            s=np.eye(3,dtype=int)[j];dd[i+1,j+1]=dd[j+1,i+1]=(at(g,p+s)-at(g,p-s)-at(g,-p+s)+at(g,-p-s))/(4*dx**2)
    return q,d,dd


def consume(path):
    from check_engineered_gravity_original_history_receiver import geometry,frame,History
    root=Path(__file__).parent;meta=json.loads(path.read_text());lane=meta['lane'];assert lane in ('G3','G4')
    pins=meta['source_git_blobs'];assert pins['run_engineered_gravity_global_seed_evolution.py']=='87e92d4e30a80b200a9650427433744563b781ed'
    assert pins['check_engineered_gravity_g3_harmonic.py']=='bf65d5c68b27dce4f132f396dc86fc3122f7f489'
    assert pins['check_hopf369_br283_284_g4_coupled.py']=='85199c26d74a2a6b280ff72c4b56de7eacf4149f'
    for name,want in pins.items():
        raw=(root/name).read_bytes();assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==want,name
    receiver=root/'check_engineered_gravity_original_history_receiver.py';assert hashlib.sha256(receiver.read_bytes()).hexdigest()==meta['receiver_sha256']
    raw_receiver=receiver.read_bytes();assert hashlib.sha1(b'blob '+str(len(raw_receiver)).encode()+b'\0'+raw_receiver).hexdigest()=='0ddcf0ba76ab9d4c6c58a1e5ab8c83011400004e'
    raw=path.with_suffix('.npz').read_bytes();assert hashlib.sha256(raw).hexdigest()==meta['history_sha256']
    with np.load(path.with_suffix('.npz'),allow_pickle=False) as f:
        t,g,v,a,dx=[f[k] for k in ('t','g','v','a','dx')];U=f['U'] if lane=='G4' else None
    assert np.array_equal(t,meta['clocks']) and len(t)==len(meta['constraints']) and g.shape==v.shape==a.shape
    kap=1.
    if lane=='G4':
        import check_hopf369_br283_284_g4_coupled as donor
        kap=donor.src.KAP
    hist=History(t,g,v,float(dx));out=[]
    for j,TIME in enumerate(t):
        q,d,dd=raw_jet(g[j],v[j],a[j],float(dx),lane);I,G,R,E,C=geometry(q,d,dd)
        T=np.zeros_like(q) if U is None else donor.matter(q[None],U[j,2,2,2][None])[0][0]
        recorded=meta['constraints'][j];assert TIME==recorded['time']
        np.testing.assert_allclose(E-kap*T,recorded['einstein'],rtol=1e-8,atol=1e-9)
        np.testing.assert_allclose(C,recorded['harmonic'],rtol=1e-8,atol=1e-9)
        x=packet(q,d,dd,E,T,kap,frame(q));x['time']=float(TIME)
        qi,di,ddi=hist.jet(float(TIME),np.zeros(len(q)-1));Ei=geometry(qi,di,ddi)[3]
        x['interpolated_metric_packet']=packet(qi,di,ddi,Ei,T,kap,frame(qi))
        x['acceleration_interpolation_difference']=float(np.max(abs(dd[0,0]-ddi[0,0])))
        out.append(x)
    return dict(lane=lane,history_sha256=meta['history_sha256'],rows=out,scope='literal finite captured jets and distinct interpolation; no continuum boundary claim')


def main():
    p=argparse.ArgumentParser();p.add_argument('--history',type=Path);p.add_argument('--receipt',type=Path,required=True);a=p.parse_args()
    result=dict(analytic_controls=selftest(),physical_admission=False,actual_history=consume(a.history) if a.history else None)
    data=json.dumps(result,indent=2)+'\n';a.receipt.write_text(data);print(data,end='')
if __name__=='__main__':main()
