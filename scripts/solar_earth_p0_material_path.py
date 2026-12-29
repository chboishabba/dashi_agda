"""Variable-storage material-path work ledger, conditional finite geometry.
All matrices come from one supplied material-state map in common coordinates.
No planetary reachability, actuator realization or physical calibration claimed.
"""
import numpy as np


def numerical_psd(A,allow_roundoff=False):
    """Opt-in numerical Gram roundoff; never an exact PSD certificate."""
    d=np.linalg.eigvalsh(A)
    tol=64*np.finfo(float).eps*len(d)*max(abs(d)) if allow_roundoff else 0.
    return bool(d.min()>=-tol)


def check(M,H,J,R,K,allow_roundoff=False):
    M,H,J,R,K=map(lambda a:np.asarray(a,float),(M,H,J,R,K))
    n=len(M)
    if not n or any(a.shape!=(n,n) for a in (M,H,J,R)) or K.ndim!=2 or K.shape[0]!=n or not K.shape[1]:
        raise ValueError('coordinate mismatch')
    if not all(np.isfinite(a).all() for a in (M,H,J,R,K)):
        raise ValueError('nonfinite geometry')
    for a in (M,H,R):
        if not np.allclose(a,a.T) or not numerical_psd(a,allow_roundoff):
            raise ValueError('passive metric required')
    if np.linalg.eigvalsh(M).min()<=0 or not np.allclose(J,-J.T):
        raise ValueError('storage/exchange geometry')
    return M,H,J,R,K


def midpoint_pencil(q0,q1,dt,model):
    """One native canonical midpoint row, shared by replay and periodic shooting."""
    if not np.isfinite(dt) or dt<=0:raise ValueError("positive duration")
    rounded=getattr(model,'reference_gram_roundoff',False)
    M0,*_=check(*model(q0),allow_roundoff=rounded); M1,*_=check(*model(q1),allow_roundoff=rounded)
    M,H,J,R,K=check(*model((q0+q1)/2),allow_roundoff=rounded)
    if M0.shape!=M.shape or M1.shape!=M.shape:raise ValueError("common coordinates")
    N0,N1=np.linalg.inv(M0),np.linalg.inv(M1); N=(N0+N1)/2
    A=J-H-R-K@K.T
    left=np.eye(len(M))-dt*A@N/2
    right=np.eye(len(M))+dt*A@N/2
    return N0,N1,N,H,R,K,left,right


def step(p,q0,q1,dt,a,model,potential,drag,efficiency=1.,recovery=0.):
    # Canonical storage coordinate p=M(q)x; the state-dependent inverse
    # metric is part of the energy. The material path is prescribed, not solved.
    p,q0,q1,a,drag=map(lambda v:np.asarray(v,float),(p,q0,q1,a,drag))
    if q0.ndim!=1 or q0.shape!=q1.shape or drag.shape!=(len(q0),)*2 or not all(np.isfinite(v).all() for v in (p,q0,q1,a,drag)):
        raise ValueError('material path')
    if not np.isfinite([dt,efficiency,recovery]).all() or dt<=0 or not 0<=efficiency<=1 or not 0<=recovery<=1:
        raise ValueError('time/efficiency')
    if not np.allclose(drag,drag.T) or np.linalg.eigvalsh(drag).min()<0:
        raise ValueError('drag metric')
    N0,N1,N,H,R,K,left,right=midpoint_pencil(q0,q1,dt,model)
    if p.shape!=(len(N),) or a.shape!=(K.shape[1],):raise ValueError('common coordinates')
    p1=np.linalg.solve(left,right@p+2*dt*K@a)
    x=N@((p+p1)/2); b=a-K.T@x
    natural=dt*(a@a-b@b); env=dt*x@H@x; receiver=dt*x@R@x
    dN=N1-N0
    param=(p@dN@p+p1@dN@p1)/4
    U0,U1=float(potential(q0)),float(potential(q1))
    if not np.isfinite([U0,U1]).all(): raise ValueError('material potential')
    dq=q1-q0; friction=float(dq@drag@dq/dt)
    control=param+U1-U0+friction
    charge=max(control,0.)-recovery*max(-control,0.)
    storage=(p1@N1@p1-p@N0@p)/2+U1-U0
    useful=efficiency*receiver; parasitic=(1-efficiency)*receiver
    return dict(p=p1,outgoing=b,natural=natural,environment=env,receiver=receiver,useful=useful,
                parasitic=parasitic,parametric=param,drag=friction,controller=control,charged=charge,
                storage=storage,residual=natural+control-env-useful-parasitic-friction-storage,
                physical_admission=False)


KEYS=('natural','environment','receiver','useful','parasitic','parametric','drag','controller','charged','storage','residual')


def replay(p,path,dt,incident,model,potential,drag,efficiency=1.,recovery=0.):
    path,dt,incident=map(lambda a:np.asarray(a,float),(path,dt,incident))
    if path.ndim!=2 or len(path)<2 or dt.shape!=(len(path)-1,) or incident.ndim!=2 or len(incident)!=len(dt):
        raise ValueError('schedule support')
    p0=np.asarray(p,float); p=p0.copy(); sums=dict.fromkeys(KEYS,0.)
    for i,h in enumerate(dt):
        z=step(p,path[i],path[i+1],h,incident[i],model,potential,drag,efficiency,recovery)
        p=z['p']
        for k in KEYS: sums[k]+=z[k]
    return dict(**sums,p=p,field_return_norm=float(np.linalg.norm(p-p0)),
                material_return_norm=float(np.linalg.norm(path[-1]-path[0])),
                net_diagnostic=sums['useful']-sums['charged'],physical_admission=False,
                restoration_certified=False)


def drag_floor(displacement,drag,duration):
    """Out-and-back minimum drag for constant PSD metric, fixed total time."""
    d,G=map(lambda a:np.asarray(a,float),(displacement,drag))
    if d.ndim!=1 or G.shape!=(len(d),)*2 or not all(np.isfinite(x).all() for x in (d,G)) or not np.isfinite(duration) or duration<=0 or not np.allclose(G,G.T) or np.linalg.eigvalsh(G).min()<0:
        raise ValueError('invalid metric or duration')
    return 4*float(d@G@d)/duration


def periodic(path,dt,incident,model,potential,drag,efficiency=1.,recovery=0.):
    """Numerical periodic orbit of a prescribed material/incident schedule.
    Distinct schedules generally have distinct initial field states; not a
    matched finite-event comparison or a certificate of physical repeatability.
    """
    path,dt,incident=map(lambda a:np.asarray(a,float),(path,dt,incident))
    if path.ndim!=2 or len(path)<2 or dt.shape!=(len(path)-1,) or incident.ndim!=2 or len(incident)!=len(dt) or not all(np.isfinite(x).all() for x in (path,dt,incident)) or np.any(dt<=0):
        raise ValueError("periodic support")
    if not np.array_equal(path[0],path[-1]): raise ValueError('material not returned')
    M,*_=check(*model(path[0]),allow_roundoff=getattr(model,'reference_gram_roundoff',False)); n=len(M)
    # Compose the exact same affine midpoint rows once, not n+1 separate
    # full ledger replays. Charge/recovery is evaluated on the final orbit.
    F=np.eye(n);offset=np.zeros(n)
    for i,h in enumerate(dt):
        *_,K,left,right=midpoint_pencil(path[i],path[i+1],h,model)
        if F.shape!=left.shape or incident[i].shape!=(K.shape[1],):raise ValueError("common periodic frame")
        z=np.linalg.solve(left,np.column_stack((right@F,right@offset+2*h*K@incident[i])))
        F,offset=z[:,:n],z[:,n]
    d,V=np.linalg.eigh(M); root=(V*np.sqrt(d))@V.T; invroot=(V/np.sqrt(d))@V.T
    contraction=float(np.linalg.norm(invroot@F@root,2))
    if contraction>=1: raise ValueError('storage-metric contraction not established')
    p=np.linalg.solve(np.eye(n)-F,offset)
    out=replay(p,path,dt,incident,model,potential,drag,efficiency,recovery)
    return dict(**out,initial_p=p,contraction=contraction,periodic_diagnostic=True)


def selftest():
    rng=np.random.default_rng(369); checks=0; worst=0.
    for _ in range(32):
        X=rng.normal(size=(3,3)); M0=X.T@X+np.eye(3)
        K0=rng.normal(size=(3,2)); J0=X-X.T
        # A synthetic shared state changes storage, loss and exchange together.
        def model(q):
            t=q[0]; M=M0+np.diag([t*t,.5*t*t,.1*t*t])
            return M,np.eye(3)*(1+t*t),J0*(1+t),np.eye(3)*.4,K0*(1+t/2)
        U=lambda q:float(q@q)/2
        drag=np.array([[.3]]); p=rng.normal(size=3); a=rng.normal(size=2)
        q0=np.array([0.]); q1=np.array([rng.uniform(.1,.5)])
        z=step(p,q0,q1,.1,a,model,U,drag,.7,.4)
        worst=max(worst,abs(z['residual'])); assert abs(z['residual'])<1e-10; checks+=1
        assert z['charged']>=z['controller']-1e-12; checks+=1
        assert np.isclose(z['useful']+z['parasitic'],z['receiver']); checks+=1
        assert step(p,q0,q0,.1,a,model,U,drag)['parametric']==0; checks+=1
        path=np.array([[0.],[q1[0]],[q1[0]],[0.]])
        dt=np.array([.4,.7,.4]); incident=np.tile(a,(3,1))
        out=replay(p,path,dt,incident,model,U,drag,.7,.4)
        assert abs(out['residual'])<1e-10; checks+=1
        assert out['drag']>=drag_floor(q1,drag,dt.sum())-1e-12; checks+=1
        assert out['material_return_norm']==0; checks+=1
        assert np.isclose(out['controller'],out['parametric']+out['drag']); checks+=1
        z=periodic(path,dt,incident,model,U,drag,.7,.4)
        assert np.allclose(replay(z['initial_p'],path,dt,incident,model,U,drag,.7,.4)['p'],z['initial_p']);checks+=1
        assert z['field_return_norm']<1e-10 and abs(z['storage'])<1e-10; checks+=1
        assert abs(z['natural']+z['controller']-z['environment']-z['receiver']-z['drag'])<1e-10; checks+=1
        assert z['contraction']<1; checks+=1
    print(f'{checks}/{checks} material-path checks PASS; max step residual {worst:.3g}')


if __name__=='__main__': selftest()
