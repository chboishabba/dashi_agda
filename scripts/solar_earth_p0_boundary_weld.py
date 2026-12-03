"""Conditional coupled exterior/interior boundary; no calibrated Earth model.
Real time-domain storage, skew exchange, passive losses and incident waves.
All traces and metrics are explicit inputs, not inferred from source proxies.
"""
import numpy as np


def adj(x):
    return x.conj().T


def matrices(M,H,J,R):
    M,H,J,R=map(lambda a:np.asarray(a,float),(M,H,J,R))
    n=len(M)
    if not n or any(a.shape!=(n,n) or not np.isfinite(a).all() for a in (M,H,J,R)):
        raise ValueError('invalid state geometry')
    for a in (M,H,R):
        if not np.allclose(a,a.T) or np.linalg.eigvalsh(a).min() < 0:
            raise ValueError('passive metric required')
    if np.linalg.eigvalsh(M).min()<=0 or not np.allclose(J,-J.T):
        raise ValueError('storage/exchange geometry')
    return M,H,J,R


def boundary(interior_trace,exterior_trace,metric):
    P,Q,G=map(lambda a:np.asarray(a,float),(interior_trace,exterior_trace,metric))
    if P.ndim!=2 or Q.ndim!=2 or P.shape[0]!=Q.shape[0] or G.shape!=(len(P),len(P)) or not len(P):
        raise ValueError('boundary support')
    if not all(np.isfinite(a).all() for a in (P,Q,G)) or not np.allclose(G,G.T) or np.linalg.eigvalsh(G).min()<=0:
        raise ValueError('boundary metric')
    return P.T@G@Q


def poynting_interface(faces,n,m):
    """Outward Poynting trace: E interior, H exterior, outward interior normal.
    Returns L_out so e^T L_out h is outward power. The skew exchange
    in assemble uses INWARD power, so pass -L_out there.
    Requires compatible tangential physical trace/face receipts separately.
    """
    L=np.zeros((n,m)); seen=set()
    for f in faces:
        if f['face_id'] in seen: raise ValueError('duplicate face')
        seen.add(f['face_id'])
        P,Q,N=map(lambda a:np.asarray(a,float),(f['E_trace'],f['H_trace'],f['normal']))
        area=float(f['area_m2'])
        if P.shape!=(3,n) or Q.shape!=(3,m) or N.shape!=(3,) or not all(np.isfinite(a).all() for a in (P,Q,N)) or not np.isfinite(area) or area<=0 or not np.isclose(np.linalg.norm(N),1):
            raise ValueError('invalid oriented face')
        L+=area*P.T@np.cross(Q.T,N).T
    if not seen: raise ValueError('no interface faces')
    return L


def inward_poynting_interface(faces,n,m):
    """Power entering the interior, with face normals outward from it."""
    return -poynting_interface(faces,n,m)


def wave_port(trace,admittance):
    """Reference real positive admittance, effort trace, power wave port."""
    C,Y=map(lambda a:np.asarray(a,float),(trace,admittance))
    if C.ndim!=2 or Y.shape!=(len(C),len(C)) or not len(C) or not all(np.isfinite(a).all() for a in (C,Y)) or not np.allclose(Y,Y.T):
        raise ValueError('port metric')
    d,V=np.linalg.eigh(Y)
    if d.min()<=0: raise ValueError('positive reference admittance required')
    return C.T@(V*np.sqrt(d))@V.T


def assemble(interior,exterior,L,K):
    # L is the inward-work coefficient, not outward Poynting flux.
    Mi,Hi,Ji,R=matrices(*interior)
    Me,He,Je,Re=matrices(*exterior)
    L,K=map(lambda a:np.asarray(a,float),(L,K))
    n,m=len(Mi),len(Me)
    if L.shape!=(n,m) or K.ndim!=2 or K.shape[0]!=m or not K.shape[1] or not np.isfinite(L).all() or not np.isfinite(K).all():
        raise ValueError('boundary dimensions')
    if np.any(Re): raise ValueError('exterior receiver not separately admitted')
    zero=np.zeros((n,m))
    M=np.block([[Mi,zero],[zero.T,Me]])
    H=np.block([[Hi,zero],[zero.T,He]])
    J=np.block([[Ji,L],[-L.T,Je]])
    Rall=np.block([[R,zero],[zero.T,Re]])
    Kall=np.vstack([np.zeros((n,K.shape[1])),K])
    return M,H,J,Rall,Kall


def spectral(interior,exterior,L,K,a,omega):
    M,H,J,Rall,Kall=assemble(interior,exterior,L,K)
    n=len(interior[0]); a=np.asarray(a,complex); L=np.asarray(L,float); K=np.asarray(K,float)
    if a.ndim!=2 or a.shape[0]!=K.shape[1] or not np.isfinite(a).all() or not np.isfinite(omega):
        raise ValueError('incident support')
    A=H-J+Rall+Kall@Kall.T+1j*omega*M
    Ai,Ae=A[:n,:n],A[n:,n:]
    if np.linalg.cond(Ae)>1e12 or np.linalg.cond(A)>1e12:
        raise ValueError('reopen unresolved modes')
    Z=np.linalg.solve(Ae,L.T); F=np.linalg.solve(Ae,K)
    S=Ai+L@Z; B=L@F
    if np.linalg.cond(S)>1e12: raise ValueError('reopen reduced operator')
    x=2*np.linalg.solve(S,B@a); z=2*F@a-Z@x
    b=a-K.T@z; y=np.vstack([x,z]); full=2*np.linalg.solve(A,Kall@a)
    work=lambda v,Q:float(np.vdot(v,Q@v).real)
    admitted=float(np.vdot(a,a).real-np.vdot(b,b).real)
    loss=work(y,H); recv=work(y,Rall)
    return dict(state=y,full=full,outgoing=b,admitted=admitted,environment=loss,receiver=recv,
                residual=admitted-loss-recv,self_energy=L@Z,drive=B,
                outgoing_feedthrough=np.eye(K.shape[1])-2*K.T@F,
                outgoing_state=K.T@Z,physical_admission=False)


def source_geometry(exterior,L,K,omega):
    """Effective source support, strength and accompanying dissipation.
    Not a physical calibration of the supplied traces or external wave ports.
    """
    M,H,J,R=matrices(*exterior)
    L,K=map(lambda a:np.asarray(a,float),(L,K))
    if L.ndim!=2 or L.shape[1]!=len(M) or K.ndim!=2 or K.shape[0]!=len(M) or not K.shape[1] or np.any(R):
        raise ValueError('external geometry')
    if not np.isfinite(L).all() or not np.isfinite(K).all() or not np.isfinite(omega):
        raise ValueError('nonfinite boundary')
    Ae=H-J+K@K.T+1j*omega*M
    if np.linalg.cond(Ae)>1e12: raise ValueError('reopen exterior modes')
    Z=np.linalg.solve(Ae,L.T); F=np.linalg.solve(Ae,K)
    B=L@F; O=K.T@Z; E=L@Z; E=(E+adj(E))/2
    T=adj(np.linalg.solve(adj(Ae),L.T))
    input_loss=T@H@adj(T); output_loss=adj(Z)@H@Z
    return dict(drive=B,outgoing_state=O,induced_loss=E,input_loss=input_loss,
                output_loss=output_loss,drive_norm=float(np.linalg.norm(B,2)),
                induced_cap=float(np.sqrt(max(0.,np.linalg.eigvalsh(E).max()))),
                physical_admission=False)


def midpoint(interior,exterior,L,K,y,a,dt):
    M,H,J,R,K=assemble(interior,exterior,L,K)
    y,a=np.asarray(y,float),np.asarray(a,float)
    if y.shape!=(len(M),) or a.shape!=(K.shape[1],) or not np.isfinite(y).all() or not np.isfinite(a).all() or not np.isfinite(dt) or dt<=0:
        raise ValueError('time support')
    A=J-H-R-K@K.T
    z=np.linalg.solve(M-dt*A/2,(M+dt*A/2)@y+2*dt*K@a)
    v=(y+z)/2; b=a-K.T@v
    natural=dt*(a@a-b@b); loss=dt*v@H@v; receiver=dt*v@R@v
    storage=(z@M@z-y@M@y)/2
    return dict(state=z,outgoing=b,natural=natural,environment=loss,receiver=receiver,
                storage=storage,residual=natural-loss-receiver-storage,physical_admission=False)


def sensitivity(A0,A1,K0,K1):
    """Fixed coordinates and norm, coercive full operator required.
    Returns an upper bound on the transfer displacement in spectral norm.
    """
    A0,A1,K0,K1=map(lambda a:np.asarray(a,complex),(A0,A1,K0,K1))
    if not all(np.isfinite(a).all() for a in (A0,A1,K0,K1)) or A0.shape!=A1.shape or K0.shape!=K1.shape:
        raise ValueError('common coordinates')
    mu=np.linalg.eigvalsh((A1+adj(A1))/2).min()
    if mu<=0: raise ValueError('coercivity unpaid')
    V0=2*np.linalg.solve(A0,K0)
    return (2*np.linalg.norm(K1-K0,2)+np.linalg.norm(A1-A0,2)*np.linalg.norm(V0,2))/mu


def selftest():
    rng=np.random.default_rng(369); checks=0; worst=0.; timeworst=0.
    for _ in range(64):
        n,m,k=4,3,2
        def block(n,recv):
            X=rng.normal(size=(n,n)); Y=rng.normal(size=(n,n))
            return X.T@X+np.eye(n),Y.T@Y+np.eye(n),X-X.T,np.eye(n)*recv
        i,e=block(n,.4),block(m,0.)
        P=rng.normal(size=(3,n)); Q=rng.normal(size=(3,m)); G=np.diag([.5,1,2])
        L=boundary(P,Q,G); K=rng.normal(size=(m,k)); a=rng.normal(size=(k,3))+1j*rng.normal(size=(k,3))
        N=np.array([0.,0.,1.]); e0=rng.normal(size=n); h0=rng.normal(size=m)
        face=dict(face_id='f',E_trace=P,H_trace=Q,normal=N,area_m2=2.)
        Lf=poynting_interface([face],n,m)
        Li=inward_poynting_interface([face],n,m)
        assert np.allclose(Li,-Lf); checks+=1
        assert np.isclose(e0@Lf@h0,2*np.cross(P@e0,Q@h0)@N); checks+=1
        assert np.allclose(poynting_interface([dict(face,normal=-N)],n,m),-Lf); checks+=1
        C=rng.normal(size=(k,m)); Y=np.diag([.5,2.]); Kw=wave_port(C,Y)
        aa=rng.normal(size=k); effort=C@h0; root=np.diag(np.sqrt(np.diag(Y)))
        bb=aa-root@effort; current=root@(aa+bb)
        assert np.allclose(C.T@current,2*Kw@aa-Kw@Kw.T@h0); checks+=1
        assert np.isclose(effort@current,aa@aa-bb@bb); checks+=1
        w=rng.uniform(.01,3); r=spectral(i,e,L,K,a,w)
        err=np.linalg.norm(r['state']-r['full']); worst=max(worst,err)
        assert err<1e-10; checks+=1
        assert abs(r['residual'])<1e-10; checks+=1
        assert np.linalg.eigvalsh((r['self_energy']+adj(r['self_energy']))/2).min()>-1e-10; checks+=1
        assert np.allclose(r['outgoing'],r['outgoing_feedthrough']@a+r['outgoing_state']@r['state'][:n]); checks+=1
        x=rng.normal(size=n+m); incident=rng.normal(size=k)
        s=midpoint(i,e,L,K,x,incident,.1); timeworst=max(timeworst,abs(s['residual']))
        assert abs(s['residual'])<1e-10; checks+=1
        assert s['receiver']>=0 and s['environment']>=0; checks+=1
        M,H,J,R,B=assemble(i,e,L,K); A0=H-J+R+B@B.T+1j*w*M
        i1=(i[0],i[1]*.8,i[2],i[3]); L1=L*1.2
        M,H,J,R,B1=assemble(i1,e,L1,K); A1=H-J+R+B1@B1.T+1j*w*M
        V0=2*np.linalg.solve(A0,B); V1=2*np.linalg.solve(A1,B1)
        assert np.linalg.norm(V1-V0,2)<=sensitivity(A0,A1,B,B1)+1e-10; checks+=1
        r1=spectral(i1,e,L1,K,a,w)
        assert np.isclose(r1['receiver']-r['receiver'],r1['admitted']-r['admitted']-(r1['environment']-r['environment'])); checks+=1
        assert spectral(i,e,L*0,K,a,w)['receiver']==0; checks+=1
        t=source_geometry(e,L,K,w); B,O,E=t['drive'],t['outgoing_state'],t['induced_loss']
        assert np.allclose(E,B@adj(B)+t['input_loss']); checks+=1
        assert np.allclose(E,adj(O)@O+t['output_loss']); checks+=1
        assert t['drive_norm']<=t['induced_cap']+1e-10; checks+=1
        assert np.linalg.norm(B-L@np.linalg.lstsq(L,B,rcond=None)[0])<1e-10; checks+=1
        assert np.linalg.norm(O,2)<=t['induced_cap']+1e-10; checks+=1
    print(f'{checks}/{checks} boundary weld controls PASS; spectral residual {worst:.3g}; time residual {timeworst:.3g}')


if __name__=='__main__': selftest()
