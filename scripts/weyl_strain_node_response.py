"""Local isolated two-band strain jet; consumes same-basis physical Bloch jets.
Numerical diagnostic, not a material Hamiltonian or certified node existence.
"""
import numpy as np

PAULI = np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])


def split(h):
    return np.trace(h).real/2, np.array([np.trace(s@h).real/2 for s in PAULI])


def response(H, dp, ds, dpp, dps, lower, tol=1e-8):
    # Jets at a known node in common Cartesian momentum and fixed physical basis.
    # For k-dependent orbital gauge, use covariant jets in compatible strain gauge.
    H,dp,ds,dpp,dps=map(lambda a:np.asarray(a,complex),(H,dp,ds,dpp,dps))
    n=len(H)
    if (H.shape!=(n,n) or dp.shape!=(3,n,n) or ds.shape!=(n,n) or
        dpp.shape!=(3,3,n,n) or dps.shape!=(3,n,n) or not 0<=lower<n-1 or tol<=0):
        raise ValueError('jet support')
    for a in (H,dp,ds,dpp,dps):
        if not np.isfinite(a).all() or not np.allclose(a,a.swapaxes(-1,-2).conj(),atol=tol,rtol=0):
            raise ValueError('finite Hermitian jets required')
    if not np.allclose(dpp,dpp.swapaxes(0,1),atol=tol,rtol=0):
        raise ValueError('mixed momentum jets must commute in this frame')
    ev,U=np.linalg.eigh(H); chosen=[lower,lower+1]; E=ev[chosen].mean()
    other=[j for j in range(n) if j not in chosen]
    if abs(ev[lower+1]-ev[lower])>tol or any(abs(ev[j]-E)<=tol for j in other):
        raise ValueError('unresolved isolated twofold node')
    W=U[:,chosen]; project=lambda a: W.conj().T@a@W
    pairs=[split(project(a)) for a in dp]
    tilt=np.array([p[0] for p in pairs]); V=np.column_stack([p[1] for p in pairs])
    if np.linalg.svd(V,compute_uv=False)[-1]<=tol:
        raise ValueError('not an invertible linear Weyl cone')
    _,g=split(project(ds)); shift=-np.linalg.solve(V,g)
    K=ds+np.einsum('i,ijk->jk',shift,dp)
    edot,res=split(project(K))
    if np.linalg.norm(res)>10*tol: raise ValueError('node tangent residual')
    Q=U[:,other]
    Wdot=Q@((Q.conj().T@K@W)/(E-ev[other])[:,None])
    jets=[]
    for i in range(3):
        total=dps[i]+np.einsum('j,jab->ab',shift,dpp[i])
        jets.append(split(project(total)+Wdot.conj().T@dp[i]@W+W.conj().T@dp[i]@Wdot))
    td=np.array([p[0] for p in jets]); vd=np.column_stack([p[1] for p in jets])
    frame=np.eye(4); frame[0,1:]=tilt; frame[1:,1:]=V
    frame_d=np.zeros((4,4)); frame_d[0,1:]=td; frame_d[1:,1:]=vd
    # Momentum/energy units must be normalized by a declared reference velocity
    # before treating the frame as a dimensionless physical coframe.
    coframe=np.linalg.inv(frame)
    return dict(shift=shift,energy_derivative=edot,tilt=tilt,V=V,tilt_derivative=td,V_derivative=vd,
                cone_metric=V.T@V,metric_derivative=vd.T@V+V.T@vd,
                chirality_orientation=int(np.sign(np.linalg.det(V))),
                coframe=coframe,coframe_derivative=-coframe@frame_d@coframe,
                remote_frame_derivative=Wdot,physical_admission=False)


def fixture():
    # Manufactured three-band model: remote-band motion and orbital frame rotation.
    V=np.array([[2.,1.,0.],[0.,3.,1.],[0.,0.,-4.]])
    D=np.array([[.3,.2,.1],[-.1,.5,.2],[.2,.1,.4]])
    g=np.array([.2,-.4,.6]); tilt=np.array([.1,.2,.3]); td=np.array([.3,-.1,.2])
    def embed(a):
        out=np.zeros((3,3),complex); out[:2,:2]=a; return out
    def spin(v): return np.einsum('a,aij->ij',v,PAULI)
    H=np.diag([0.,0.,5.]).astype(complex)
    dp=np.array([embed(tilt[i]*np.eye(2)+spin(V[:,i])) for i in range(3)])
    A=np.array([[0,0,1.],[0,0,1j],[-1.,1j,0]],complex)
    comm=lambda a:A@a-a@A
    ds=embed(.7*np.eye(2)+spin(g))+comm(H)
    # Add nonzero remote-band momentum derivative: moving projector matters.
    dp[0,0,2]=dp[0,2,0]=.8
    dps=np.array([embed(td[i]*np.eye(2)+spin(D[:,i]))+comm(dp[i]) for i in range(3)])
    dpp=np.zeros((3,3,3,3),complex)
    return H,dp,ds,dpp,dps,V,D,g,A


def selftest():
    H,dp,ds,dpp,dps,V,D,g,A=fixture(); r=response(H,dp,ds,dpp,dps,0)
    assert np.allclose(r['shift'],-np.linalg.solve(V,g))
    assert r['chirality_orientation']==-1
    assert np.linalg.norm(r['remote_frame_derivative'])>0
    # Independent finite-difference via spectral projection along node tangent.
    h=1e-5; gs=[]; ts=[]
    for sign in (-1,1):
        a=sign*h; ev,W=np.linalg.eigh(H+a*(ds+np.einsum('i,ijk->jk',r['shift'],dp)))
        jets=[split(W[:,:2].conj().T@(dp[i]+a*dps[i])@W[:,:2]) for i in range(3)]
        v=np.column_stack([j[1] for j in jets]); gs.append(v.T@v); ts.append([j[0] for j in jets])
    assert np.allclose((gs[1]-gs[0])/(2*h),r['metric_derivative'],atol=1e-7)
    assert np.allclose((np.array(ts[1])-ts[0])/(2*h),r['tilt_derivative'],atol=1e-7)
    rng=np.random.default_rng(369)
    for _ in range(12):
        U,_=np.linalg.qr(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)))
        tr=lambda a:U@a@U.conj().T
        z=response(*map(tr,(H,dp,ds,dpp,dps)),0)
        for key in ('shift','energy_derivative','tilt','cone_metric','tilt_derivative','metric_derivative','chirality_orientation'):
            assert np.allclose(z[key],r[key],atol=1e-9)
    for badH,badDP in ((np.zeros_like(H),dp),(H,np.zeros_like(dp))):
        try: response(badH,badDP,ds,dpp,dps,0)
        except ValueError: pass
        else: raise AssertionError('unresolved cone admitted')
    print('PASS: 5 local cone checks, 84 basis-invariance checks, 2 refusals')
    print('node tangent',r['shift'],'energy tangent',r['energy_derivative'])
    print('cone metric derivative',r['metric_derivative'])


if __name__=='__main__': selftest()
