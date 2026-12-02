"""Original F8 shared-clock finite all-15-component retarded comparison.

Background-relative quadratic harmonic gauge, actual known bulk and material sources,
finite artificial outer collar. No coupled continuum or physical acceptance.
"""
import argparse
import hashlib
import inspect
import json
import time
from pathlib import Path

import numpy as np
import sympy as s
from scipy.interpolate import CubicSpline

PINS = {
    "check_f8_quadratic_wall_geometry.py": "0bf37eed33b20aa6fd5f95cd1a04f30a4ce0e1c5",
    "check_f8_wall_cross_coefficient.py": "e72f27fc4f80902d554c269bd52ad6afaeac6ff7",
    "check_f8_original_wall_geometry_history.py": "5f90d65d4207e2f324eeb0ce6576ec8aaed3a69b",
    "check_engineered_gravity_endpoint_receiver_w19.py": "a9b18d9d59cf0166a22083c7165f84f3f2a5d50a",
    "check_f8_actual_pair_sample.py": "5bb7677bd208281153418c64441cddcd7b04fa66",
    "check_f8_directional_mode_campaign.py": "73573f56b38504d30ec1f9231021351b62eaa4dc",
    "check_f8_shared_history.py": "e7ab0564117729dce1d639c907e227e927c06167",
    "check_f8_quadratic_relative_harmonic.py": "0b9717f24631600f0b30f857ac80eb2268b68990",
    "check_f8_characteristic_history.py": "f559bc7906e3e70156f45aec4dd7e15c9cdd3595",
    "check_f8_full_band_wall_controller.py": "6a03d87d4ddd13455105377fbe20b97ff7d7a102",
    "check_f8_full_band_ward_attachment.py": "526ecadf585401bb89ab8baa2292f3261a75aa3a",
    "check_f8_full_pair_source.py": "647269cb54d332f8e021eedeb2f5965088e64198",
    "check_f8_actual_pair_sample.py": "5bb7677bd208281153418c64441cdd7b04fa66",
    "check_f8_gn_tensor_transfer.py": "1cb4a0b01be328202bd3178960663c96f5c20d57",
    "check_f8_coupled_collar.py": "029a4e3469b4e387751743921f822871e9a4e953",
    "check_f8_material_full_ward.py": "2efebccde77cc3712db3403c448d1dde395adfc5",
    "check_f8_material_clock_controller.py": "620d099b679e965e3927fdc917c8645e0ed365bd",
    "check_f8_nonzero_convolution.py": "5205575600a27580e9abb6329db45ad52f7d39fa",
    "check_f8_wall_fourier_gauss.py": "c8c335d6eb7ca67cd107ba1e3c8908c7e35b3fd9",
    "check_f8_homogeneous_mass.py": "f77686e160d47f535a98a164e0e227b8aebf80a6",
    "check_f8_original_zero_history.py": "28ed96d1433cd8e3988258fe2b8c784c977b6065",
    "check_f8_tt_retarded.py": "008530679491dbcc88d4ecc18d3c58dac33c89cd",
    "check_f8_scalar_vector_wall.py": "dfa3e90c6655498278c697ae01eb881c9050cc26",
    "check_f8_source_bianchi_reduction.py": "177c1c4ff41ea1878f5d68cc480eaeeec8ca89b9",
    "check_engineered_gravity_original_history_receiver.py": "0ddcf0ba76ab9d4c6c58a1e5ab8c83011400004e"
}
E = np.diag([-1.,1.,1.,1.,1.])
I4 = np.eye(4)
IDS = [(i,j) for i in range(5) for j in range(i,5)]

def pins():
    for name,want in PINS.items():
        b=Path(__file__).with_name(name).read_bytes()
        got=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
        if got!=want: raise ValueError(('source pin mismatch',name,got,want))

def identity(config):
    payload=dict(config=config,pins=PINS,implementation=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    return hashlib.sha256(json.dumps(payload,sort_keys=True).encode()).hexdigest()

def save(path,**data):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_suffix('.tmp')
    with tmp.open('wb') as f: np.savez_compressed(f,**data)
    tmp.replace(path)

def load(path,token):
    with np.load(path,allow_pickle=False) as f:
        if str(f['identity'])!=token: raise ValueError('checkpoint identity mismatch')
        return {k:f[k] for k in f.files}

def progress(label,i,total,start):
    elapsed=max(time.monotonic()-start,1e-9)
    rate=i/elapsed
    print(label,i,'/',total,'rate',round(rate,3),'/s ETA',round((total-i)/max(rate,1e-9),1),'s',flush=True)

def capture_history(K,cells,nh,nodes,end):
    # The original owner is not edited. Instrument only its read-only obs()
    # return seam; capture exactly the same RK4 state as wall/controller sees.
    import check_f8_characteristic_history as ch
    import check_f8_full_band_wall_controller as wall
    src=inspect.getsource(ch.evolve)
    needle='return mass,flux,h[:,0].copy(),W[:,0].copy(),np.max(abs(h[:,-1]))'
    if src.count(needle)!=1: raise ValueError('original observation seam changed')
    clocks=[];states=[]
    def observe(t,y):
        clocks.append(float(t));states.append(y.copy())
    env=dict(vars(ch));env['_capture_original_state']=observe
    exec(compile(src.replace(needle,'_capture_original_state(t,y)\n        '+needle),
                 ch.__file__+':readonly-capture','exec'),env)
    original=wall.evolve
    try:
        wall.evolve=env['evolve']
        H=wall.History(K=K,cells=cells,nh=nh,nodes=nodes,end=end)
    finally: wall.evolve=original
    clocks=np.array(clocks);states=np.array(states)
    if not np.allclose(clocks,H.h.x,rtol=0,atol=8*np.finfo(float).eps): raise ValueError('wall clock mismatch')
    # Original obs clocks can differ by roundoff from the returned grid.
    clocks=H.h.x.copy()
    if not np.array_equal(states[:,0,:,0],H.h(clocks)): # spline endpoint rounding allowed
        if not np.allclose(states[:,0,:,0],H.h(clocks),rtol=1e-13,atol=1e-15):
            raise ValueError('wall state mismatch')
    W=(states[:,1]+states[:,2])/2
    if not np.allclose(W[:,:,0],H.ht(clocks),rtol=1e-13,atol=1e-15):
        raise ValueError('wall velocity mismatch')
    return H,clocks,states

def geo(t,n):
    q=np.arcsinh(t)-n
    a=np.sinh(q);c=np.cosh(q);B=np.sqrt(1+t*t)
    N=c/B;Nn=-a/B;Nt=N*(a/c-t/B)/B
    return a,c,N,Nn,Nt

def bulk_jets(H,history,t,n):
    # Evaluate one captured characteristic history, not repeated independent
    # evolutions ending at different clocks. Preserve H_t-NW and H_n-V.
    normal=np.linspace(0,.5,history.c.shape[-1])
    v=history(t);vt=history(t,1)
    sp=CubicSpline(normal,v,axis=-1)
    hp,r,l=sp(n)
    hn,rn,ln=sp(n,1)
    ht=CubicSpline(normal,vt[0],axis=-1)(n)
    W=(r+l)/2;V=(r-l)/2;Wn=(rn+ln)/2;Vn=(rn-ln)/2
    a,c,N,Nn,Nt=geo(t,n)
    Wt=N*Vn+(Nn-3*N*c/a)*V-3*N/a*W-N*H.kh**2/a**2*hp
    jets=np.stack([hp,N*W,V,Nt*W+N*Wt,Nn*W+N*Wn,Vn],axis=1)
    return CubicSpline(H.kh,jets,axis=0),np.stack([ht-N*W,hn-V])

def rotation():
    z=np.array([1.,2.,3.]);z/=np.linalg.norm(z)
    x=np.cross(z,[0.,0.,1.]);x/=np.linalg.norm(x)
    return np.column_stack([x,np.cross(z,x),z])

def kernel_tables(K,k,nodes,Q):
    from check_f8_full_band_wall_controller import triangles
    from check_f8_nonzero_convolution import project
    from check_f8_characteristic_history import coefficient
    if k>=2*K:return []
    tab=[]
    for p,q,w in triangles(k,K,K,nodes):
        rp,rq=np.linalg.norm(p),np.linalg.norm(q)
        cp,cq=coefficient(np.array([rp,rq]))
        tab.append((p,q,w*cp*cq,rp,rq,project(Q,p),project(Q,q)))
    return tab

def source_at(t,n,interp,table,wall_polarization=False):
    from check_f8_actual_pair_sample import transform
    from check_f8_full_pair_source import jets,ordered
    from check_f8_quadratic_relative_harmonic import ordered_gauge
    raw=np.zeros((5,5),complex);swap=raw.copy();negative=raw.copy()
    gauge=np.zeros(5,complex);ggrad=np.zeros((5,5),complex)
    wallgeo=None
    if n==0:
        from check_f8_quadratic_wall_geometry import linear,zerojet
        if wall_polarization:
            from check_f8_quadratic_wall_geometry import quadratic
        else:
            from check_f8_wall_cross_coefficient import quadratic
        from check_f8_characteristic_history import bump
        wallgeo=linear(t,zerojet());wallgeo['matter_cross']=np.zeros(4,complex)
    a,_,_,_,_=geo(t,n);z=1/a;B=np.sqrt(1+z*z)
    # Deferred reconstruction: one transformed jet per distinct radius, not
    # once per azimuthal pair. Preserve quadrature summation order.
    cache={}
    def jet_at(r):
        if r not in cache:cache[r]=transform(t,n,interp(r))[1]
        return cache[r]
    for p,q,w,rp,rq,A,G in table:
        gp=jet_at(rp);gq=jet_at(rq)
        P,Q=jets(p,A,*gp),jets(q,G,*gq)
        raw+=w*ordered(P,Q,z);swap+=w*ordered(Q,P,z)
        negative+=w*ordered(jets(-p,A,*gp),jets(-q,G,*gq),z)
        v,s=ordered_gauge(P,Q,z);u,h=ordered_gauge(Q,P,z)
        gauge+=w*(v+u)/2;ggrad+=w*(s+h)/2
        if wallgeo is not None:
            # GN relative spatial TT jets, same coefficient-free history,
            # same signed pair and cp*cq quadrature weight as Ricci.
            Pi=np.zeros((4,4));Pj=Pi.copy();Pi[1:,1:]=bump(t)*A;Pj[1:,1:]=bump(t)*G
            vals=quadratic(t,jets(p,A,*interp(rp)),jets(q,G,*interp(rq)),Pi,Pj)
            for name,value in vals.items():wallgeo[name]+=w*value
    # Same normal-parallel GN orthonormal frame as the bulk operator.
    L=np.eye(5)*z
    L[0,0]=L[4,4]=z*B;L[0,4]=L[4,0]=-z*z
    if not np.allclose(L.T@(E/z**2)@L,E,rtol=1e-12,atol=1e-12):
        raise ValueError('frame conversion')
    sym=(raw+swap+raw.T+swap.T)/4
    Ric=L.T@sym@L;V=L.T@gauge;S=L.T@ggrad@L
    return Ric,raw,swap,negative,V,S,wallgeo

def _source_phase(args):
    from check_f8_material_clock_controller import source_shear_bound
    K=args.cutoff
    # Original controller charge A=1, S=1 (c+=1,c-=0); actual shear coefficient.
    muS=float(source_shear_bound()+1)
    if args.mode_k is None:
        modes=[0.,.75*K,2.5*K];rot=rotation()
    else:
        from check_f8_directional_mode_campaign import rotation as directional_rotation
        modes=[args.mode_k];rot=directional_rotation(args.direction)
    config=dict(K=K,cells=args.cells,nh=args.histories,nodes=args.nodes,end=args.end,
                normal_cells=args.normal_cells,source_times=args.source_times,muS=muS,
                modes=modes,rotation=rot.tolist(),wall_kernel='polarization' if args.wall_polarization else 'mixed-coefficient')
    capture_config=dict(K=K,cells=args.cells,nh=args.histories,nodes=args.nodes,end=args.end)
    shared=None
    if args.shared_history is not None:
        from check_f8_shared_history import acquire
        import check_f8_full_band_wall_controller as wall
        shared=acquire(args.shared_history,capture_config,identity(capture_config),capture_history,wall,save)
        config['shared_history_digest']=shared[3]
    token=identity(config);file=args.work/'source.npz'
    n=np.linspace(0,1/8,args.normal_cells+1);ts=np.linspace(1,args.end,args.source_times)
    ks=np.array(config['modes']);Q=rot.T@np.diag([0.,1.,-1.])@rot
    old=load(file,token) if file.exists() else None
    if old is not None and len(old['Q'])==len(ts):
        print('source complete',token,flush=True);return
    print('capturing original characteristic and retarded controller history',flush=True)
    H,clock,states=(capture_history(**capture_config) if shared is None else shared[:3])
    print('original history captured; constructing signed convolution tables',flush=True)
    history=CubicSpline(clock,states,axis=0)
    tables=[kernel_tables(K,k,args.nodes,Q) for k in ks]
    from check_f8_quadratic_wall_geometry import linear,zerojet
    wallnames=list(linear(1.,zerojet()))+['matter_cross']
    names=['Q','raw','swap','negative','gauge_quadratic','gauge_gradient','Q_reduced','jet_defect','T','C','R','controller']+['wall_'+x for x in wallnames]
    rows={key:list(old[key]) if old is not None else [] for key in names}
    start=time.monotonic();first=len(rows['Q'])
    if first>len(ts) or any(len(v)!=first for v in rows.values()):raise ValueError('incomplete clock checkpoint')
    partial=file.with_name('source.partial.npz')
    slice_names=('bulk','raw','swap','negative','gauges','grads','defects')
    for i in range(first,len(ts)):
        t=ts[i];slices={key:[] for key in slice_names};wallvals=None
        if partial.exists():
            part=load(partial,token);cursor=int(part['clock_index'])
            if cursor==i-1 and i==first:
                # Interrupted after publishing the complete previous clock.
                partial.unlink()
            else:
                if cursor!=i:raise ValueError('partial clock index mismatch')
                slices={key:list(part[key]) for key in slice_names}
                done=len(slices['bulk'])
                if not 1<=done<=len(n) or any(len(v)!=done for v in slices.values()) or not np.array_equal(part['normal_prefix'],n[:done]):
                    raise ValueError('partial normal prefix mismatch')
                wallvals=[part['wall_'+key] for key in wallnames]
                expected_shapes=[(len(ks),5,5)]*4+[(len(ks),5),(len(ks),5,5),(2,len(H.kh))]
                if any(np.asarray(slices[key]).shape!=(done,)+shape for key,shape in zip(slice_names,expected_shapes)):
                    raise ValueError('partial source slice shape mismatch')
                if not all(np.isfinite(v).all() for v in [*map(np.asarray,slices.values()),*wallvals]):
                    raise ValueError('nonfinite partial source')
        for j in range(len(slices['bulk']),len(n)):
            x=n[j];interp,defect=bulk_jets(H,history,t,x)
            v=[source_at(t,x,interp,tab,args.wall_polarization) for tab in tables]
            b,a,c,d,g,h=map(np.array,zip(*(row[:6] for row in v)))
            if j==0:wallvals=[np.array([row[6][name] for row in v]) for name in wallnames]
            for key,value in zip(slice_names,(b,a,c,d,g,h,defect)):
                if not np.isfinite(value).all():raise ValueError(('nonfinite source slice',key))
                slices[key].append(value)
            if not all(np.isfinite(v).all() for v in wallvals):raise ValueError('nonfinite wall slice')
            save(partial,identity=token,clock_index=i,normal_prefix=n[:j+1],
                 **{key:np.array(v) for key,v in slices.items()},
                 **{'wall_'+key:value for key,value in zip(wallnames,wallvals)})
            progress('source normal slices',(i-first)*len(n)+j+1,(len(ts)-first)*len(n),start)
        bulk,raw,swap,negative,gauges,grads,defects=(slices[key] for key in slice_names)
        T,C,R=map(np.array,zip(*(H.known_ward(t,k,Qrot=Q,muS=muS) for k in ks)))
        vals=[np.array(bulk).swapaxes(0,1),np.array(raw).swapaxes(0,1),
              np.array(swap).swapaxes(0,1),np.array(negative).swapaxes(0,1),
              np.array(gauges).swapaxes(0,1),np.array(grads).swapaxes(0,1),
              (np.array(bulk)-np.array(grads)).swapaxes(0,1),np.array(defects),T,C,R,H.ctrl(t)]+wallvals
        for key,val in zip(names,vals):
            if not np.isfinite(val).all():raise ValueError(('nonfinite source',key))
            rows[key].append(val)
        save(file,identity=token,config=json.dumps(config,sort_keys=True),t=ts,n=n,k=ks,
             rotation=rot,**{key:np.array(v) for key,v in rows.items()})
        partial.unlink(missing_ok=True)
        progress('source clocks',i+1-first,len(ts)-first,start)
    print('source packet complete',token,'finite band and collar only',flush=True)

def source_phase(args):
    # Original coefficient evaluation is expensive and repeatedly sees the
    # same exact radial arguments. Cache only identical argument vectors;
    # do not change quadrature, grouping or reduction order.
    from functools import lru_cache
    import check_f8_characteristic_history as ch
    import check_f8_full_band_wall_controller as wall
    original,original_wall=ch.coefficient,wall.coefficient
    @lru_cache(maxsize=32768)
    def cached(key):return original(np.array(key,dtype=float))
    def coefficient(k):return cached(tuple(np.asarray(k,dtype=float))).copy()
    try:
        ch.coefficient=wall.coefficient=coefficient
        _source_phase(args)
        print('original coefficient cache',cached.cache_info(),flush=True)
    finally:
        ch.coefficient,wall.coefficient=original,original_wall

def pack(p):
    return np.stack([p[...,i,j] for i,j in IDS],axis=-1)

def unpack(v):
    p=np.zeros(v.shape[:-1]+(5,5),dtype=v.dtype)
    for j,(a,b) in enumerate(IDS):p[...,a,b]=p[...,b,a]=v[...,j]
    return p

def material(t,k,h,ht,u,ut,v,vt,R):
    b=1/t;B=np.sqrt(1+b*b);w=b**4/12;K=b*b/(3*B)-w
    Kt=-b**3*(2+b*b)/(3*B**3)+4*b*w
    l=h[0,0];m=h[1:,0];J=h[1:,1:];tr=np.trace(J)
    q=np.array([0.,0.,k/t]);D=1j*q@v-tr/2;L=ut+l/2;vel=vt-b*v
    dr=w*D+K*L-3*b*K*u
    dp=w*D/3+K*L+(Kt+3*b*K)*u
    T=np.diag([-dr,dp,dp,dp]).astype(complex)
    T[0,1:]=w*(m-vel)-K*1j*q*u
    T[1:,0]=w*vel+K*(m+1j*q*u)
    C4=-(ht[0,0]+np.trace(ht[1:,1:]))/2+1j*q@m
    utt=-(3*b+Kt/K)*ut-(q@q+3*b*b)*u+C4-(3*b+Kt/(2*K))*l+R[0]/K
    vtt=ht[1:,0]+b*vt-b*b*v+1j*q*(1j*q@v/3-tr/6-l/2)+R[1:]/w
    return T,utt,vtt

def boundary(t,k,p,pt,m,mv,C,R):
    b=1/t;B=np.sqrt(1+b*b);K0=np.diag([-1/B,-B,-B,-B]);tau=np.trace(K0)
    h=p[:4,:4];ht=pt[:4,:4];zz=p[4,4]
    T,utt,vtt=material(t,k,h,ht,m[0],mv[0],m[1:],mv[1:],R)
    K1=-3*T+np.trace(T)*I4+C
    dn=np.zeros((5,5),complex)
    dn[:4,:4]=2*E[:4,:4]@K1+h@K0-K0@h+zz*E[:4,:4]@K0
    # Keep any failure of source/metric stress symmetry as a signed residual.
    skew=(dn-dn.T)/2;dn=(dn+dn.T)/2
    dn[4,4]=np.trace(E[:4,:4]@dn[:4,:4])-2*tau*zz+2*np.trace(K0@E[:4,:4]@h)
    return dn,np.r_[utt,vtt],T,skew

def coefficients():
    from check_f8_gn_tensor_transfer import coefficients as donor
    t,n=s.symbols('t n',positive=True)
    A,N,Bt,Bx,V=donor(t,n);a=t*A
    drift=3*N*s.diff(a,n)/a
    vli=-N*s.diff(drift,n)/2-drift**2/4
    # Undo the donor's fixed-time normal conjugation; evolve p, not a^(3/2)p.
    return s.lambdify((t,n),(Bt,*Bx,V-vli*s.eye(15)),'numpy',cse=True)

def divtrace(t,k,n,p,pt,pn):
    # Actual frame connections of the original GN geometry.
    a,c,N,Nn,_=geo(t,n);h=1/a;kn=-c/a;k0=Nn/N
    C=np.zeros((5,5,5));C[0,4,0]=C[0,0,4]=k0
    for j in range(1,4):
        C[j,0,j]=C[j,j,0]=h
        C[j,4,j]=-kn;C[j,j,4]=kn
    deriv=np.zeros((5,5,5),complex)
    deriv[0]=pt/N;deriv[3]=1j*k/a*p;deriv[4]=pn
    cov=np.array([deriv[j]-C[j].T@p-p@C[j] for j in range(5)])
    return np.einsum('a,aab->b',np.diag(E),cov)-np.einsum('ab,cba->c',E,deriv)/2

def tidal(t,k,p,pt,ptt):
    # Linear intrinsic second-order metric contribution only; NOT complete
    # order-two tidal observable (quadratic first-order/frame terms separate).
    from check_engineered_gravity_original_history_receiver import geometry
    D=np.diag([1.,t,t,t]);Dt=np.diag([0.,1.,1.,1.]);kvec=1j*k
    h=D@p[:4,:4]@D
    ht=Dt@p[:4,:4]@D+D@pt[:4,:4]@D+D@p[:4,:4]@Dt
    htt=D@ptt[:4,:4]@D+2*(Dt@pt[:4,:4]@D+D@pt[:4,:4]@Dt+Dt@p[:4,:4]@Dt)
    dh=np.zeros((4,4,4),complex);ddh=np.zeros((4,4,4,4),complex)
    dh[0]=ht;dh[3]=kvec*h;ddh[0,0]=htt;ddh[0,3]=ddh[3,0]=kvec*ht;ddh[3,3]=-k*k*h
    g=np.diag([-1.,t*t,t*t,t*t]);d=np.zeros((4,4,4));dd=np.zeros((4,4,4,4))
    d[0]=np.diag([0.,2*t,2*t,2*t]);dd[0,0]=np.diag([0.,2.,2.,2.])
    # Complex-step derivative of the analytic Riemann implementation, once
    # for each real Fourier quadrature (no Hermitian norm in geometry()).
    out=0j
    for f,phase in ((np.real,1),(np.imag,1j)):
        eps=1e-20
        R=geometry(g+1j*eps*f(h),d+1j*eps*f(dh),dd+1j*eps*f(ddh))[2]
        out+=phase*R[0,1:,0,1:].imag/eps/t**2
    return out

def solve_mode(data,j,work,dt_requested,zero=False):
    ts=data['t'];n=data['n'];dn=n[1]-n[0];k=float(data['k'][j])
    if len(data['Q'])!=len(ts):raise ValueError('incomplete source')
    if not np.allclose(np.diff(n),dn):raise ValueError('nonuniform collar')
    Q,C,R,G,Qraw=[CubicSpline(ts,np.zeros_like(data[key][:,j]) if zero else data[key][:,j],axis=0)
           for key in ('Q_reduced','C','R','gauge_quadratic','Q')]
    fun=coefficients()
    steps=int(np.ceil((ts[-1]-ts[0])/min(dt_requested,.15*dn,.15/(1+k))))
    dt=(ts[-1]-ts[0])/steps;clocks=np.linspace(ts[0],ts[-1],steps+1)
    token=identity(dict(source=str(data['identity']),k=k,steps=steps,zero=zero,
                        source_sha=hashlib.sha256((work/'source.npz').read_bytes()).hexdigest()))
    file=work/('zero_' if zero else 'response_')/('mode_%d.npz'%j)
    old=load(file,token) if file.exists() else None
    Nn=len(n);shape=(Nn,15)
    y=np.zeros(2*Nn*15+8,complex)
    def split(y):
        z=2*Nn*15
        return unpack(y[:z//2].reshape(shape)),unpack(y[z//2:z].reshape(shape)),y[z:z+4],y[z+4:]
    def fixed(y):
        p,v,m,mv=split(y)
        # Homogeneous mixed-normal wall gauge and finite outer Dirichlet.
        for a in (p,v):
            a[0,:4,4]=a[0,4,:4]=0;a[-1]=0
        return np.r_[pack(p).ravel(),pack(v).ravel(),m,mv]
    def rhs(t,y,diagnostic=False):
        p,v,m,mv=split(fixed(y));C0=C(t);R0=R(t)
        want,macc,T,skew=boundary(t,k,p[0],v[0],m,mv,C0,R0)
        # C_n^(2)=C_n^lin+C_n^quad; coefficient of dn p_nn is 1/2.
        want[4,4]-=2*G(t)[0,4]
        # Interior centred derivatives, ghost normal values at the wall.
        pn=np.zeros_like(p);pnn=np.zeros_like(p)
        pn[1:-1]=(p[2:]-p[:-2])/(2*dn)
        pnn[1:-1]=(p[2:]-2*p[1:-1]+p[:-2])/dn**2
        pn[0]=want;pnn[0]=2*(p[1]-p[0]-dn*want)/dn**2
        acc=np.zeros_like(p);q=Q(t)
        for i,x in enumerate(n[:-1]):
            a,c,N,Nnormal,_=geo(t,x);Bt,B1,B2,B3,V=fun(t,x)
            z=N*N*(pack(pnn[i])+(Nnormal/N-3*c/a)*pack(pn[i])-k*k/a**2*pack(p[i]))
            z+=Bt@pack(v[i])+(1j*k/t*B3+V)@pack(p[i])-2*N*N*pack(q[i])
            acc[i]=unpack(z)
        acc[0,:4,4]=acc[0,4,:4]=0
        result=np.r_[pack(v).ravel(),pack(acc).ravel(),mv,macc]
        if not diagnostic:return result
        # Independent one-sided/centred spatial difference; not the ghost
        # derivative used to impose the boundary.
        actual=np.gradient(p,n,axis=0,edge_order=2)
        cg=np.array([divtrace(t,k,x,p[i],v[i],actual[i]) for i,x in enumerate(n)])
        full=cg+G(t)
        raw=Qraw(t);qb=np.gradient(raw,n,axis=0,edge_order=2);qt=Qraw(t,1)
        bianchi=np.array([divtrace(t,k,x,raw[i],qt[i],qb[i]) for i,x in enumerate(n)])
        rb=np.gradient(q,n,axis=0,edge_order=2);rt=Q(t,1)
        reduced_bianchi=np.array([divtrace(t,k,x,q[i],rt[i],rb[i]) for i,x in enumerate(n)])
        res=actual[0]-want;res[:4,4]=res[4,:4]=p[0,:4,4] # Dirichlet, not Neumann
        return result,(full,cg,G(t),bianchi,reduced_bianchi,res,skew,T,tidal(t,k,p[0],v[0],acc[0]))
    names=['state','harmonic','harmonic_linear','harmonic_quadratic','source_bianchi','reduced_source_bianchi','boundary','boundary_skew','linear_stress','linear_tidal']
    rows={name:list(old[name]) if old is not None else [] for name in names}
    if old is not None and len(rows['state'])==len(clocks):
        print('response complete',k,flush=True);return
    if old is not None:
        y=rows['state'][-1].copy()
        first=len(rows['state'])-1
    else:first=0
    start=time.monotonic()
    for i in range(first,len(clocks)):
        t=clocks[i]
        if i>first or old is None:
            _,diag=rhs(t,y,True)
            for name,val in zip(names,[y.copy(),*diag]):rows[name].append(val)
            if not all(np.isfinite(val).all() for val in [y,*diag]):
                raise ValueError(('nonfinite retarded trajectory',k,i))
            # Atomic checkpoint of complete ordered trajectory, per actual clock.
            save(file,identity=token,t=clocks,n=n,k=k,dt=dt,**{name:np.array(val) for name,val in rows.items()})
            if i%16==0 or i==steps:progress('response k='+str(k),i+1-first,len(clocks)-first,start)
        if i==steps:break
        a=rhs(t,y);b=rhs(t+dt/2,fixed(y+dt*a/2))
        c=rhs(t+dt/2,fixed(y+dt*b/2));d=rhs(t+dt,fixed(y+dt*c))
        y=fixed(y+dt*(a+2*b+2*c+d)/6)
    if zero and np.max(abs(np.array(rows['state'])))!=0:raise ValueError('zero control failed')
    print('finite retarded comparison',k,'max harmonic',np.max(abs(rows['harmonic'])),
          'max boundary residual',np.max(abs(rows['boundary'])),flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('phase',choices=['source','solve','zero-control'])
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--cutoff',type=float,default=40.)
    p.add_argument('--cells',type=int,default=128)
    p.add_argument('--histories',type=int,default=6)
    p.add_argument('--nodes',type=int,default=2)
    p.add_argument('--end',type=float,default=1.05)
    p.add_argument('--normal-cells',type=int,default=8)
    p.add_argument('--source-times',type=int,default=5)
    p.add_argument('--dt',type=float,default=.001)
    p.add_argument('--mode-k',type=float);p.add_argument('--direction',nargs=3,type=float)
    p.add_argument('--shared-history',type=Path,help='reuse immutable original radial/controller dense history')
    p.add_argument('--wall-polarization',action='store_true',help='independent original three-evaluation wall comparator')
    a=p.parse_args();pins()
    if (a.mode_k is None)!=(a.direction is None):p.error('mode-k and direction must be supplied together')
    if a.mode_k is not None and (not 0<=a.mode_k<3*a.cutoff or not np.isfinite(a.direction).all() or np.linalg.norm(a.direction)==0):p.error('invalid finite-band directional mode')
    if not(1<a.end<=1.1 and a.cutoff>0 and a.cells>=64 and a.histories>=4 and
           a.nodes>=2 and a.normal_cells>=4 and a.source_times>=4 and a.dt>0):
        p.error('small original finite collar comparison only')
    if a.phase=='source':source_phase(a);return
    with np.load(a.work/'source.npz',allow_pickle=False) as f:data={key:f[key] for key in f.files}
    if str(data['identity'])!=identity(json.loads(str(data['config']))):raise ValueError('source identity mismatch')
    for j in range(len(data['k'])):solve_mode(data,j,a.work,a.dt,a.phase=='zero-control')

if __name__=='__main__':main()
