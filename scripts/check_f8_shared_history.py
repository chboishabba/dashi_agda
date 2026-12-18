"""Lossless shared original characteristic/controller history; no new interpolation."""
import hashlib
import json
from pathlib import Path
import numpy as np
import scipy
from scipy.interpolate import PPoly
from scipy.integrate import OdeSolution
from scipy.integrate._ivp.rk import Dop853DenseOutput

SCALE=1e8


def digest(arrays):
    h=hashlib.sha256()
    for name in sorted(arrays):
        a=np.ascontiguousarray(arrays[name])
        if a.dtype.hasobject:raise ValueError('object payload refused')
        h.update(json.dumps([name,a.dtype.str,list(a.shape)],separators=(',',':')).encode())
        h.update(a.tobytes())
    return h.hexdigest()


def encode(H,clock,states,sol):
    if not sol.success or type(sol.sol) is not OdeSolution:raise ValueError('invalid original dense solution')
    seg=sol.sol.interpolants
    if not seg or any(type(x) is not Dop853DenseOutput for x in seg):raise ValueError('DOP853 owner changed')
    return dict(clock=clock,states=states,kh=H.kh,kr=H.kr,h_c=H.h.c,ht_c=H.ht.c,
                ctrl_ts=sol.sol.ts,ctrl_F=np.stack([x.F for x in seg]),
                ctrl_y=np.stack([x.y_old for x in seg]))


def restore(arrays,K,cells,nh,nodes,end,history_type):
    a=arrays;t=a['clock'];states=a['states'];kh=a['kh'];kr=a['kr'];ts=a['ctrl_ts'];F=a['ctrl_F'];y=a['ctrl_y']
    if (t.ndim!=1 or len(t)<2 or t[0]!=1 or abs(t[-1]-end)>1e-14 or np.any(np.diff(t)<=0)
        or states.shape!=(len(t),3,nh,cells+1) or kh.shape!=(nh,) or kr.shape!=(2*nh-1,)
        or not np.array_equal(kh,K*(1-np.cos(np.linspace(0,np.pi,nh)))/2)
        or not np.array_equal(kr,2*K*(1-np.cos(np.linspace(0,np.pi,2*nh-1)))/2)
        or a['h_c'].shape!=(4,len(t)-1,nh) or a['ht_c'].shape!=(4,len(t)-1,nh)
        or ts.ndim!=1 or len(ts)<2 or ts[0]!=1 or ts[-1]!=end or np.any(np.diff(ts)<=0)
        or F.shape!=(len(ts)-1,7,6*len(kr)) or y.shape!=(len(ts)-1,6*len(kr))):
        raise ValueError('shared history shape/clock mismatch')
    if not all(np.isfinite(x).all() for x in a.values()):raise ValueError('nonfinite history')
    H=history_type.__new__(history_type);H.K=K;H.nodes=nodes;H.kh=kh;H.kr=kr
    H.h=PPoly(a['h_c'],t,axis=0);H.ht=PPoly(a['ht_c'],t,axis=0)
    sol=OdeSolution(ts,[Dop853DenseOutput(ts[i],ts[i+1],y[i],F[i]) for i in range(len(ts)-1)])
    H.ctrl=lambda t:sol(t).reshape(2,len(kr),3)/SCALE
    np.testing.assert_allclose(H.h(t),states[:,0,:,0],rtol=1e-13,atol=1e-15)
    np.testing.assert_allclose(H.ht(t),(states[:,1,:,0]+states[:,2,:,0])/2,rtol=1e-13,atol=1e-15)
    if np.max(abs(H.ctrl(1.)))!=0:raise ValueError('nonzero initial controller')
    return H,t,states


def acquire(path,config,identity,capture,wall,save):
    """Capture the original solve_ivp result once; restore its exact dense segments."""
    path=Path(path);spec=dict(config=config,identity=identity,numpy=np.__version__,scipy=scipy.__version__)
    token=json.dumps(spec,sort_keys=True,separators=(',',':'))
    if path.exists():
        with np.load(path,allow_pickle=False) as f:
            if str(f['spec'])!=token:raise ValueError('shared history identity mismatch; use new path')
            a={k:f[k] for k in f.files if k not in ('spec','payload_sha256')}
            if digest(a)!=str(f['payload_sha256']):raise ValueError('shared history payload changed')
        print('shared history hit',path,flush=True)
    else:
        original=wall.solve_ivp;calls=[]
        def observe(*args,**kwargs):
            sol=original(*args,**kwargs);calls.append(sol);return sol
        try:
            wall.solve_ivp=observe
            H,t,states=capture(**config)
        finally:wall.solve_ivp=original
        if len(calls)!=1:raise ValueError('original controller capture seam changed')
        a=encode(H,t,states,calls[0]);restored,_,_=restore(a,**config,history_type=wall.History)
        # Direct original-versus-restored at knots and off-knot clocks, without fitting.
        for x in np.unique(np.r_[t,calls[0].sol.ts,(calls[0].sol.ts[:-1]+calls[0].sol.ts[1:])/2]):
            np.testing.assert_array_equal(restored.h(x),H.h(x))
            np.testing.assert_array_equal(restored.ht(x),H.ht(x))
            np.testing.assert_array_equal(restored.ctrl(x),H.ctrl(x))
        save(path,spec=token,payload_sha256=digest(a),**a)
        print('shared history captured',path,flush=True)
    H,t,states=restore(a,**config,history_type=wall.History)
    return H,t,states,digest(a)


def selftest():
    """Actual SciPy dense-output roundtrip and exact stale/corrupt cache refusals."""
    import tempfile
    from types import SimpleNamespace
    from scipy.integrate import solve_ivp
    from scipy.interpolate import CubicSpline
    class History:pass
    wall=SimpleNamespace(History=History,solve_ivp=solve_ivp);calls=[]
    config=dict(K=8.,cells=4,nh=4,nodes=2,end=1.05)
    def capture(K,cells,nh,nodes,end):
        calls.append(1);H=History();H.K=K;H.nodes=nodes
        H.kh=K*(1-np.cos(np.linspace(0,np.pi,nh)))/2
        H.kr=2*K*(1-np.cos(np.linspace(0,np.pi,2*nh-1)))/2
        t=np.linspace(1,end,6);S=np.zeros((len(t),3,nh,cells+1))
        S[:,0]=((t-1)**3)[:,None,None]*(1+H.kh)[None,:,None]
        S[:,1]=S[:,2]=3*((t-1)**2)[:,None,None]*(1+H.kh)[None,:,None]
        H.h=CubicSpline(t,S[:,0,:,0]);H.ht=CubicSpline(t,S[:,1,:,0]);n=6*len(H.kr)
        sol=wall.solve_ivp(lambda t,y:np.sin(t*np.arange(1,n+1))-.5*y,(1,end),np.zeros(n),method='DOP853',dense_output=True,rtol=1e-9,atol=1e-12)
        H.ctrl=lambda t:sol.sol(t).reshape(2,len(H.kr),3)/SCALE
        return H,t,S
    def save(p,**a):
        with p.open('wb') as f:np.savez_compressed(f,**a)
    with tempfile.TemporaryDirectory() as root:
        p=Path(root)/'history.npz';a=acquire(p,config,'original',capture,wall,save);b=acquire(p,config,'original',capture,wall,save)
        assert len(calls)==1 and a[3]==b[3]
        for t in np.linspace(1,config['end'],101):np.testing.assert_array_equal(a[0].ctrl(t),b[0].ctrl(t))
        try:acquire(p,config,'changed',capture,wall,save)
        except ValueError:pass
        else:raise AssertionError('stale identity accepted')
        with np.load(p,allow_pickle=False) as f:data={k:f[k] for k in f.files}
        data['states'][1,0,0,0]+=1;save(p,**data)
        try:acquire(p,config,'original',capture,wall,save)
        except ValueError:pass
        else:raise AssertionError('corrupt payload accepted')
    print('PASS exact dense segment and spline roundtrip, cache reuse, stale identity and payload refusal')

if __name__=='__main__':selftest()
