"""Weld existing causal multifluid, Maxwell complex, exterior waves and load.
Fixed composition and geometry only; all physical traces and rates supplied.
No source covariance, actuator reachability or planetary admission inferred.
"""
import numpy as np
from solar_earth_p0_maxwell import maxwell
from solar_earth_p0_multifluid import cell
from solar_earth_p0_boundary_weld import inward_poynting_interface, wave_port
from solar_earth_p0_causal import midpoint


def assemble(Me,W,C,D,G,cells,faces,exterior,trace,Y,B,T,L,K):
    n,m=len(Me),len(W)
    M0,H0,J0=maxwell(Me,np.zeros((n,n)),np.zeros((n,n)),W,C,D,G)
    dims=[3*(len(c["species"])+1) for c in cells]
    Me0,He,Je=map(lambda a:np.asarray(a,float),exterior)
    B,T,L,K=map(lambda a:np.asarray(a,float),(B,T,L,K))
    p=len(K); ext=len(Me0); ni=n+m+sum(dims)+p; total=ni+ext
    M=np.zeros((total,total)); H=M.copy(); J=M.copy(); R=M.copy()
    M[:n+m,:n+m]=M0; J[:n+m,:n+m]=J0
    heat=[]; currents=[]; ids=set(); pos=n+m
    for c,d in zip(cells,dims):
        if c["cell_id"] in ids: raise ValueError("duplicate cell")
        ids.add(c["cell_id"])
        Mc,Hc,Jc=cell(Me,np.zeros((n,n)),c["electric_trace"],c["B_T"],
                       c["species"],c["rho_neutral_kg_m3"],c["volume_m3"])
        ix=np.r_[np.arange(n),np.arange(pos,pos+d)]
        M[pos:pos+d,pos:pos+d]=Mc[n:,n:]
        h=np.zeros_like(M); h[np.ix_(ix,ix)]=Hc
        H+=h; J[np.ix_(ix,ix)]+=Jc; heat.append(h)
        currents.append((pos,d,c))
        pos+=d
    if not heat: raise ValueError("no material support")
    if B.shape[0]!=n or T.shape!=(B.shape[1],p) or L.shape!=(B.shape[1],)*2:
        raise ValueError("receiver shape")
    for a in (K,L,Me0,He):
        if a.ndim!=2 or a.shape[0]!=a.shape[1] or not np.isfinite(a).all() or not np.allclose(a,a.T):
            raise ValueError("storage or loss metric")
        if np.linalg.eigvalsh(a).min()<=0: raise ValueError("strict supplied metric")
    if Je.shape!=Me0.shape or not np.allclose(Je,-Je.T): raise ValueError("exterior exchange")
    if not np.isfinite(B).all() or not np.isfinite(T).all(): raise ValueError("receiver trace")
    sl=slice(pos,ni); M[sl,sl]=K; R[sl,sl]=np.eye(p)
    R[:n,:n]=B@L@B.T; J[:n,sl]=-B@T; J[sl,:n]=T.T@B.T
    M[ni:,ni:]=Me0; H[ni:,ni:]=He; J[ni:,ni:]=Je
    F=inward_poynting_interface(faces,n,ext)
    J[:n,ni:]=F; J[ni:,:n]=-F.T
    P=np.zeros((total,len(Y))); P[ni:]=wave_port(trace,Y)
    return dict(M=M,H=H,J=J,R=R,P=P,heat=heat,currents=currents,
                n=n,m=m,ni=ni,G=np.asarray(G),D=np.asarray(D),W=np.asarray(W),
                F=F,B=B,T=T,L=L,load_slice=sl,exterior_loss=He)


def normalized(model):
    # Energy-coordinate diagonal equilibration; congruence preserves work.
    M,H,J,R,P=(model[k] for k in ("M","H","J","R","P"))
    s=1/np.sqrt(np.diag(M)); congr=lambda A:s[:,None]*A*s[None,:]
    return s,congr(M),congr(H),congr(J),congr(R),s[:,None]*P


def spectral(model,omega,a):
    s,M,H,J,R,P=normalized(model); a=np.asarray(a,complex)
    if a.shape!=(P.shape[1],) or not np.isfinite(a).all() or not np.isfinite(omega):
        raise ValueError("incident support")
    A=H-J+R+P@P.T+1j*omega*M
    if np.linalg.cond(A)>1e12: return dict(status="REOPEN_MODE",physical_admission=False)
    x=np.linalg.solve(A,2*P@a); b=a-P.T@x
    work=lambda Q:float(np.vdot(x,Q@x).real)
    natural=float(np.vdot(a,a).real-np.vdot(b,b).real)
    return dict(status="CONDITIONAL",state=s*x,outgoing=b,natural=natural,
                loss=work(H),receiver=work(R),residual=natural-work(H)-work(R),
                physical_admission=False)


def step(model,x,q,a,force,dt,temperature,capacity,conductance,ambient,heat_control,efficiency):
    s,M,H,J,R,P=normalized(model)
    x,q,a,force,temperature,capacity,conductance,ambient,heat_control=map(
        lambda z:np.asarray(z,float),(x,q,a,force,temperature,capacity,conductance,ambient,heat_control))
    n,m,ni,G=(model[k] for k in ("n","m","ni","G"))
    if x.shape!=s.shape or force.shape!=s.shape or q.shape!=(G.shape[1],) or a.shape!=(P.shape[1],):
        raise ValueError("state support")
    if not all(np.isfinite(z).all() for z in (x,q,a,force,temperature,capacity,conductance,ambient,heat_control)) or not np.isfinite([dt,efficiency]).all() or dt<=0 or not 0<=efficiency<=1:
        raise ValueError("finite state and step")
    # Controller acts on material momentum only. No untagged EM injection.
    if np.any(force[:n+m]) or np.any(force[model["load_slice"].start:]):
        raise ValueError("unadmitted controller port")
    k=len(model["heat"])
    if any(z.shape!=(k,) for z in (temperature,capacity,conductance,ambient,heat_control)) or np.any(temperature<=0) or np.any(capacity<=0) or np.any(conductance<0) or np.any(ambient<=0) or np.any(heat_control<0):
        raise ValueError("thermal support")
    y,_,_=midpoint(M,H+R+P@P.T,J,x/s,2*P@a+s*force,dt)
    y=s*y; v=(x+y)/2; b=a-model["P"].T@v
    natural=dt*(a@a-b@b); control=dt*v@force
    heat=np.array([dt*v@h@v for h in model["heat"]])
    # Internal drag deposit is not an external loss.
    temp=(capacity*temperature+heat+dt*heat_control+dt*conductance*ambient)/(capacity+dt*conductance)
    export=dt*conductance@(temp-ambient)
    control+=dt*heat_control.sum()
    receiver=dt*v@model["R"]@v; exterior=dt*v[ni:]@model["exterior_loss"]@v[ni:]
    storage=(y@model["M"]@y-x@model["M"]@x)/2+capacity@(temp-temperature)
    current=np.zeros(n)
    for pos,d,c in model["currents"]:
        vs=v[pos:pos+d-3].reshape(-1,3)
        j=sum(ns*charge*vel for (ns,charge,_,_),vel in zip(c["species"],vs))
        current+=c["volume_m3"]*np.asarray(c["electric_trace"]).T@j
    effort=model["B"].T@v[:n]
    current+=model["B"]@(model["L"]@effort+model["T"]@v[model["load_slice"]])
    current-=model["F"]@v[ni:]
    q1=q-dt*G.T@current
    return dict(state=y,charge=q1,temperature=temp,natural_J=natural,
                signed_control_J=control,useful_J=efficiency*receiver,
                parasitic_J=(1-efficiency)*receiver,thermal_export_J=export,
                exterior_loss_J=exterior,storage_change_J=storage,drag_heat_J=heat,
                residual_J=natural+control-receiver-export-exterior-storage,
                physical_admission=False)


def selftest():
    from itertools import combinations
    def inc(high,low):
        a=np.zeros((len(high),len(low)),int)
        for i,t in enumerate(high):
            for j in range(len(t)): a[i,low.index(t[:j]+t[j+1:])]=(-1)**j
        return a
    vertices=list(range(4)); edges=list(combinations(vertices,2)); faces=list(combinations(vertices,3))
    G=inc(edges,[(v,) for v in vertices]); C=inc(faces,edges); D=inc([tuple(vertices)],faces)
    rng=np.random.default_rng(369); checks=0
    for _ in range(32):
        n,m=6,4; Me=np.eye(n); W=np.eye(m)
        cells=[dict(cell_id=i,electric_trace=rng.normal(size=(3,n)),B_T=[0,0,.4],
                    species=[[2.,-1.,.2,.5],[2.,1.,2.,.7]],
                    rho_neutral_kg_m3=3.,volume_m3=2.) for i in range(2)]
        fs=[dict(face_id=0,E_trace=rng.normal(size=(3,n)),H_trace=rng.normal(size=(3,3)),normal=[0,0,1],area_m2=2.)]
        model=assemble(Me,W,C,D,G,cells,fs,(np.eye(3),np.eye(3),np.zeros((3,3))),
                       np.eye(3),np.eye(3),rng.normal(size=(n,2)),np.eye(2),np.eye(2),np.eye(2))
        x=rng.normal(size=len(model["M"])); q=G.T@Me@x[:n]; a=rng.normal(size=3)
        f=np.zeros_like(x); f[n+m:model["load_slice"].start]=rng.normal(size=18)
        z=step(model,x,q,a,f,.05,[300,301],[10,12],[.1,.2],[290,290],[.2,.3],.8)
        assert abs(z["residual_J"])<1e-9; checks+=1
        assert np.allclose(G.T@Me@z["state"][:n],z["charge"]); checks+=1
        assert np.allclose(D@np.linalg.solve(W,z["state"][n:n+m]),D@np.linalg.solve(W,x[n:n+m])); checks+=1
        assert np.all(z["drag_heat_J"]>=-1e-12); checks+=1
        assert z["useful_J"]>=0 and z["parasitic_J"]>=0; checks+=1
        t=spectral(model,1.3,a+1j*rng.normal(size=3))
        assert t["status"]=="CONDITIONAL" and abs(t["residual"])<1e-9; checks+=1
        assert np.allclose(model["J"],-model["J"].T); checks+=1
    print(f"{checks}/{checks} conditional spatial multifluid controls PASS")


if __name__=="__main__": selftest()
