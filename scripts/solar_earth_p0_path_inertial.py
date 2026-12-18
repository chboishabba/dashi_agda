"""Compatible finite inertial path transport; manufactured reference, no physical admission."""
import numpy as np
from scipy.sparse import csr_matrix, coo_matrix, block_diag, bmat, diags, kron
from scipy.sparse.linalg import splu
from solar_earth_p0_path_current import weak_check
from solar_earth_p0_multifluid import cell
from solar_earth_p0_conservative_transport import step, kinetic
from solar_earth_p0_entropy import energy as eos_energy, midpoint as entropy_midpoint, deposit_heat, exchange_heat


def velocity_trace(N,volumes,G,tails,heads,area):
    """Centered face number flux using supplied endpoint tangent and face measure.
    The face quadrature is a reference, not a certified physical dual volume.
    """
    N,volumes,G,tails,heads,area=map(lambda a:np.asarray(a,float),(N,volumes,G,tails,heads,area))
    nv,k=N.shape; ne=len(G)
    if G.shape!=(ne,nv) or volumes.shape!=(nv,) or area.shape!=(ne,) or tails.shape!=(ne,3) or heads.shape!=(ne,3): raise ValueError('face support')
    if not all(np.isfinite(a).all() for a in (N,volumes,G,tails,heads,area)) or np.any(N<=0) or np.any(volumes<=0) or np.any(area<=0): raise ValueError('positive face support')
    if not np.array_equal(G,np.sign(G)) or np.any((G==1).sum(1)!=1) or np.any((G==-1).sum(1)!=1): raise ValueError('incidence')
    if not np.allclose(np.linalg.norm(tails,axis=1),1) or not np.allclose(np.linalg.norm(heads,axis=1),1): raise ValueError('unit tangent')
    i=[];j=[];w=[]
    for e,g in enumerate(G):
        for a,t in ((int(np.argmin(g)),tails[e]),(int(np.argmax(g)),heads[e])):
            for s in range(k):
                i.extend([e*k+s]*3);j.extend(range(3*(a*k+s),3*(a*k+s)+3));w.extend(.5*area[e]*N[a,s]/volumes[a]*t)
    return coo_matrix((w,(i,j)),shape=(ne*k,nv*k*3)).tocsr()



def material_pencil_directional(N,dN,mass,charge,volumes,G,L,tails,heads,area,fields,nu,nfield):
    """Exact-in-algebra M,A derivatives of this owner's frozen material
    Maxwell-midpoint pencil, keeping the original source/load frame fixed.
    Input dN is an arbitrary signed material direction with positive base N.
    This does NOT include the entropy-pressure Jacobian, donor remap or
    modulation of the external incident/source ports.
    """
    from solar_earth_p0_multifluid import density_pencil_directional
    N=np.asarray(N,float);dN=np.asarray(dN,float)
    G=np.asarray(G,float);L=csr_matrix(L)
    nv,k=N.shape;ne=len(G)
    mass=np.asarray(mass,float);charge=np.asarray(charge,float)
    volumes=np.asarray(volumes,float);nu=np.asarray(nu,float)
    fields=np.asarray(fields,float)
    if dN.shape!=N.shape or fields.shape!=(nv,3) or nu.shape!=(nv,k-1) or volumes.shape!=(nv,) or np.any(volumes<=0) or np.any(N<=0) or L.shape!=(nfield,ne):
        raise ValueError("material pencil tangent support")
    if not all(np.isfinite(x).all() for x in (N,dN,mass,charge,volumes,nu,fields)):
        raise ValueError("finite material tangent")
    # W depends linearly on cell number density. Reuse the original
    # oriented face quadrature; never force dN to be positive.
    ta=np.asarray(tails,float);tb=np.asarray(heads,float);area=np.asarray(area,float)
    if ta.shape!=(ne,3) or tb.shape!=(ne,3) or area.shape!=(ne,) or np.any(area<=0):
        raise ValueError("trace geometry")
    ii=[];jj=[];ww=[]
    for edge,g in enumerate(G):
        if np.sum(g==-1)!=1 or np.sum(g==1)!=1 or np.any((g!=0)&(g!=1)&(g!=-1)):
            raise ValueError("oriented incidence")
        for a,t in ((int(np.argmin(g)),ta[edge]),(int(np.argmax(g)),tb[edge])):
            for species in range(k):
                ii.extend([edge*k+species]*3)
                jj.extend(range(3*(a*k+species),3*(a*k+species)+3))
                ww.extend(.5*area[edge]*dN[a,species]/volumes[a]*t)
    dW=coo_matrix((ww,(ii,jj)),shape=(ne*k,nv*k*3)).tocsr()
    Q=coo_matrix((np.tile(charge,ne),
                  (np.repeat(np.arange(ne),k),np.arange(ne*k))),
                 shape=(ne,ne*k)).tocsr()
    dB=L@Q@dW
    blocks=[[],[],[]]
    for i in range(nv):
        derivatives=density_pencil_directional(fields[i],N[i],dN[i],
                                                mass,charge,nu[i])
        for dest,z in zip(blocks,derivatives):dest.append(csr_matrix(z))
    dMv,dHv,dJv=[block_diag(rows,format="csr") for rows in blocks]
    zero=csr_matrix((nfield,nfield))
    dM=block_diag((zero,dMv),format="csr")
    dA=bmat([[zero,-dB],[dB.T,dJv-dHv]],format="csr")
    return dict(dM=dM,dA=dA,dW=dW,dB=dB,
                physical_admission=False,entropy_jacobian_included=False,
                donor_tangent_included=False)


def advance_directional(base,K,L,G,C,x,N,P,U,mass,charge,formation,
                        elements,volumes,tails,heads,area,fields,nu,dt,other,
                        entropy,wave,material_force,external_heat,
                        dx,dN,dP,dother,dE,dmaterial_force,dexternal_heat,
                        dincident=None):
    """Complete one-step directional differential of the existing
    nonlinear entropy + Maxwell/multifluid + conservative remap evolution.

    Fixed mesh, material species, background B, collisions, source/receiver
    trace, eta and dt. Input is the FULL initial state direction, not a
    separately fitted response operator. Flux donor choice is directional
    and requires strict remaining donor inventory. The nonlinear RF pump
    and the subsequent trajectory-level restoring policy are separate.
    """
    from solar_earth_p0_entropy import (
        midpoint_directional,deposit_heat_directional,
        exchange_heat_directional,energy_directional,deposit_heat)
    from solar_earth_p0_conservative_transport import remap_directional,kinetic
    x,N,P,U,other,E=map(lambda z:np.asarray(z,float),
                        (x,N,P,U,other,entropy[0]))
    dx,dN,dP,dother,dE=map(lambda z:np.asarray(z,float),
                            (dx,dN,dP,dother,dE))
    mass=np.asarray(mass,float)
    if (not np.all(U==0) or dx.shape!=x.shape or dN.shape!=N.shape or
        dP.shape!=P.shape or dother.shape!=other.shape or dE.shape!=E.shape):
        raise ValueError("same entropy-state direction")
    if any(not np.isfinite(a).all() for a in (dx,dN,dP,dother,dE)):
        raise ValueError("finite material direction")
    c,theta,ref=entropy[1:]
    Pw=csr_matrix(wave["P"])
    V=csr_matrix(wave["receiver_factor"])
    R=V@V.T
    incident=np.asarray(wave["incident"],float)
    dinc=np.zeros_like(incident) if dincident is None else np.asarray(dincident,float)
    if dinc.shape!=incident.shape or Pw.shape!=(len(x),len(incident)):
        raise ValueError("fixed source frame")
    fm=np.asarray(material_force,float)
    dfm=np.asarray(dmaterial_force,float)
    qheat=np.asarray(external_heat,float)
    dqheat=np.asarray(dexternal_heat,float)
    if fm.shape!=P.shape or dfm.shape!=P.shape or qheat.shape!=E.shape or dqheat.shape!=E.shape:
        raise ValueError("actuator direction support")
    result=advance(base,K,L,G,C,x,N,P,U,mass,charge,formation,
                   elements,volumes,tails,heads,area,fields,nu,dt,other,
                   entropy=entropy,wave=wave,external_heat=qheat,
                   material_force=fm,retain_pencil=True)
    pr=result["pencil"]
    n=len(x);nv,k=N.shape;ne=len(G)
    z=material_pencil_directional(N,dN,mass,charge,volumes,G,L,
                                   tails,heads,area,fields,nu,n)
    dW=z["dW"]
    W=velocity_trace(N,volumes,G,tails,heads,area)
    vel=P/(N[:,:,None]*mass[None,:,None])
    dvel=(dP-vel*mass[None,:,None]*dN[:,:,None])/(
        N[:,:,None]*mass[None,:,None])
    dx0=np.r_[dx,dvel.ravel()]
    dexternal=np.r_[2*(Pw@dinc),dfm.ravel()]
    implicit=midpoint_directional(
        pr["M"],pr["A"],pr["pre"],n,W,np.asarray(G,float),
        N,E,volumes,c,theta,ref,dt,pr["external_force"],
        z["dM"],z["dA"],dx0,dW,dN,dE,dexternal)
    if np.linalg.norm(implicit["primal"]-pr["post"])>1e-9*max(
            np.linalg.norm(pr["post"]),1e-20):
        raise ValueError("different primal entropy midpoint")
    y=pr["post"]
    dy=implicit["derivative"]
    vm=(pr["pre"][n:]+y[n:])/2
    dvm=(dx0[n:]+dy[n:])/2
    F=dt*(W@vm).reshape(ne,k)
    dF=dt*(dW@vm+W@dvm).reshape(ne,k)
    vmend=y[n:].reshape(nv,k,3)
    dvmend=dy[n:].reshape(nv,k,3)
    Pmid=N[:,:,None]*mass[None,:,None]*vmend
    dPmid=mass[None,:,None]*(dN[:,:,None]*vmend+N[:,:,None]*dvmend)
    remap=remap_directional(N,Pmid,mass,np.asarray(G,float),F,
                            dN,dPmid,dF,np.zeros(nv),np.zeros(nv))
    if (np.linalg.norm(remap["N"]-result["N"])>1e-9 or
        np.linalg.norm(remap["P"]-result["P"])>1e-9):
        raise ValueError("material remap mismatch")
    Av=pr["A"][n:,n:]
    dAv=z["dA"][n:,n:]
    Hv=-(Av+Av.T)/2
    dHv=-(dAv+dAv.T)/2
    # The same local velocity/drag quadratic form, partitioned by cell.
    heat=np.empty(nv);dheat=np.empty(nv)
    for i in range(nv):
        sl=slice(3*k*i,3*k*(i+1))
        vloc=vm[sl];dvloc=dvm[sl]
        Hloc=Hv[sl,sl];dHloc=dHv[sl,sl]
        heat[i]=dt*(vloc@(Hloc@vloc))
        dheat[i]=dt*(2*dvloc@(Hloc@vloc)+vloc@(dHloc@vloc))
    if np.min(heat)<-1e-12*max(1.,np.max(np.abs(heat))):
        raise ValueError("negative physical drag heat")
    Eadv=implicit["entropy"]
    dEadv=implicit["entropy_endpoint_tangent"]
    Eheat,dEheat=deposit_heat_directional(
        remap["N"],Eadv,volumes,c,theta,ref,
        heat+remap["mixing_heat"],
        remap["dN"],dEadv,dheat+remap["dmixing_heat"])
    Eend,dEend=exchange_heat_directional(
        remap["N"],Eheat,volumes,c,theta,ref,qheat,
        remap["dN"],dEheat,dqheat)
    if np.linalg.norm(Eend-result["entropy_data"]["entropy"])>1e-9*max(
            1.,np.linalg.norm(Eend)):
        raise ValueError("entropy heat composition mismatch")
    xm=(x+y[:n])/2
    dxm=(dx+dy[:n])/2
    Denv=csr_matrix(base[1])
    D=Denv+R+Pw@Pw.T
    src=2*(Pw@incident)
    dsrc=2*(Pw@dinc)
    do=dother+dt*(csr_matrix(K).T@(dsrc-D@dxm))
    port=Pw.T@xm
    dport=Pw.T@dxm
    natural=dt*(2*dport@(incident-port)+2*port@dinc)
    receiver=2*dt*(V.T@xm)@(V.T@dxm)
    loss=2*dt*xm@(Denv@dxm)
    material=dt*(dvm@fm.ravel()+vm@dfm.ravel())
    def kdir(N0,P0,dN0,dP0):
        v0=P0/(N0[:,:,None]*mass[None,:,None])
        return float(np.sum(v0*dP0-.5*mass[None,:]*
                            np.sum(v0*v0,axis=2)*dN0))
    start=float(x@(csr_matrix(base[0])@dx)
        +kdir(N,P,dN,dP)+energy_directional(
            N,E,volumes,c,theta,ref,dN,dE).sum())
    finish=float(y[:n]@(csr_matrix(base[0])@dy[:n])
        +kdir(remap["N"],remap["P"],remap["dN"],remap["dP"])
        +energy_directional(remap["N"],Eend,volumes,c,theta,ref,
                            remap["dN"],dEend).sum())
    return dict(state=result["state"],N=result["N"],P=result["P"],
        other=result["other"],entropy=result["entropy_data"]["entropy"],
        dstate=dy[:n],dN=remap["dN"],dP=remap["dP"],
        dother=do,dentropy=dEend,
        signed_natural_work_tangent_J=float(natural),
        receiver_work_tangent_J=float(receiver),
        useful_work_tangent_J=float(wave["eta"]*receiver),
        environment_loss_tangent_J=float(loss),
        signed_material_work_tangent_J=float(material),
        storage_change_tangent_J=finish-start,
        whole_ledger_tangent_J=float(
            finish-start+receiver+loss-natural-dqheat.sum()-material),
        implicit_residual=implicit["linear_residual"],
        implicit_iterations=implicit["iterations"],
        zero_flux_count=int(remap["zero_flux_count"]),
        physical_admission=False,restoration_certified=False,
        complete_local_directional_step=True)


def advance(base,K,L,G,C,x,N,P,U,mass,charge,formation,elements,volumes,tails,heads,area,fields,nu,dt,other,potential=None,entropy=None,wave=None,frozen_only=False,external_heat=None,material_force=None,retain_pencil=False,polarization=None,controller=None):
    """Frozen midpoint Lorentz/drag then donor-positive momentum remap.
    Optional quadratic density energy, separate from advected thermal storage.
    No physical equation of state, reactions, or external actuation.
    """
    S,D,J=map(csr_matrix,base);K,L=map(csr_matrix,(K,L));G,C,x,N,P,U,mass,charge,formation,elements,volumes,fields,nu,other=map(lambda a:np.asarray(a,float),(G,C,x,N,P,U,mass,charge,formation,elements,volumes,fields,nu,other))
    nv,k=N.shape;n=len(x);ne=len(G)
    if not np.isfinite(dt) or dt<=0 or k<2 or charge.shape!=(k,) or mass.shape!=(k,) or charge[-1]!=0 or np.any(charge[:-1]==0) or np.any(mass<=0) or P.shape!=(nv,k,3) or U.shape!=(nv,) or np.any(U<0) or fields.shape!=(nv,3) or nu.shape!=(nv,k-1) or np.any(nu<=0) or C.shape!=(K.shape[1],nv) or L.shape!=(n,ne) or other.shape!=(K.shape[1],): raise ValueError('material support')
    if not all(np.isfinite(a).all() for a in (x,N,P,U,mass,charge,formation,elements,fields,nu,other)): raise ValueError('nonfinite material')
    # The existing base is the common EM/exterior/receiver-storage
    # geometry. Its D excludes separately tagged source and receiver loss.
    Denv=D
    source_force=np.zeros(n); Pw=None; Rw=csr_matrix((n,n))
    if wave is not None:
        Pw=csr_matrix(wave['P']); Rw=csr_matrix(wave['R'])
        incident=np.asarray(wave['incident'],float)
        eta=float(wave['eta'])
        if Pw.shape[0]!=n or Pw.shape[1]==0 or incident.shape!=(Pw.shape[1],) or Rw.shape!=(n,n) or not 0<=eta<=1:
            raise ValueError('wave support')
        if not all(np.isfinite(a).all() for a in (Pw.data,Rw.data,incident)) or np.linalg.norm((Rw-Rw.T).data)>1e-12:
            raise ValueError('wave metric')
        # The load is a Gram of a supplied physical receiver trace.
        V=csr_matrix(wave['receiver_factor'])
        if V.shape[0]!=n or not np.isfinite(V.data).all() or np.linalg.norm((Rw-V@V.T).data)>1e-12*max(np.linalg.norm(Rw.data),1e-300):
            raise ValueError('receiver factor')
        D=Denv+Rw+Pw@Pw.T
        source_force=2*(Pw@incident)
    controller_port=None
    controller_incident=None
    if controller is not None:
        controller_port=csr_matrix(controller["P"])
        controller_incident=np.asarray(controller["incident"],float)
        if (controller_port.shape[0]!=n or controller_port.shape[1]==0 or
            controller_incident.shape!=(controller_port.shape[1],) or
            not np.isfinite(controller_incident).all() or
            not np.isfinite(controller_port.data).all()):
            raise ValueError("independent controller source port support")
        # The controller scattering port remains connected even at zero drive.
        # It is never silently attributed to the natural incident channel.
        D=D+controller_port@controller_port.T
        source_force=source_force+2*(controller_port@controller_incident)
    weak_check(K,L,G,C)
    if np.linalg.norm((J@K).data)>1e-10: raise ValueError('not Maxwell gradient')
    W=velocity_trace(N,volumes,G,tails,heads,area)
    Q=coo_matrix((np.tile(charge,ne),(np.repeat(np.arange(ne),k),np.arange(ne*k))),shape=(ne,ne*k)).tocsr();B=L@Q@W
    blocks=[[],[],[]]
    for i in range(nv):
        sp=np.column_stack((N[i,:-1]/volumes[i],charge[:-1],mass[:-1],nu[i]))
        mats=cell(np.eye(3),np.zeros((3,3)),np.zeros((3,3)),fields[i],sp,N[i,-1]*mass[-1]/volumes[i],volumes[i])
        for out,a in zip(blocks,mats):out.append(a[3:,3:])
    Mv,Hv,Jv=[block_diag(a,format='csr') for a in blocks]
    M=block_diag((S,Mv),format='csr');A=bmat([[J-D,-B],[B.T,Jv-Hv]],format='csr')
    x0=np.r_[x,(P/(N[:,:,None]*mass[None,:,None])).ravel()]
    nvel=nv*k*3; Z=None; mu0=None; alpha=None; ref=None
    entropy_data=None
    if external_heat is not None and entropy is None: raise ValueError('external heat needs EOS chart')
    if entropy is not None:
        if potential is not None or np.any(U!=0): raise ValueError('duplicate internal energy')
        E,c,theta,dref=map(lambda a:np.asarray(a,float),entropy)
        if E.shape!=N.shape or any(a.shape!=(k,) for a in (c,theta,dref)) or not all(np.isfinite(a).all() for a in (E,c,theta,dref)) or any(np.any(a<=0) for a in (c,theta,dref)): raise ValueError('entropy support')
        e0=eos_energy(N,E,volumes,c,theta,dref)
    if potential is not None:
        ref,alpha=map(lambda a:np.asarray(a,float),potential)
        if ref.shape!=N.shape or alpha.shape!=N.shape or not np.isfinite(ref).all() or not np.isfinite(alpha).all() or np.any(ref<=0) or np.any(alpha<=0): raise ValueError('positive density potential')
        # mu = alpha*(N-ref); separate compressive store Uc = sum(mu²/alpha)/2.
        # Z v = dN/dt; its transpose supplies the pressure-like force.
        Z=kron(csr_matrix(G.T),csr_matrix(np.eye(k)),format='csr')@W
        mu0=(alpha*(N-ref)).ravel();M=block_diag((M,diags(1/alpha.ravel())),format='csr')
        A=bmat([[J-D,-B,None],[B.T,Jv-Hv,-Z.T],[None,Z,csr_matrix((nv*k,nv*k))]],format='csr')
        x0=np.r_[x0,mu0]
    external_force=np.r_[source_force,np.zeros(len(x0)-n)]
    if material_force is not None:
        material_force=np.asarray(material_force,float)
        if material_force.shape!=P.shape or not np.isfinite(material_force).all():raise ValueError('material actuator support')
        external_force[n:n+nvel]=material_force.ravel()
    # Force is a generalized physical force on species momenta, not
    # a free reset of field, charge or particle inventories.
    if frozen_only:
        if polarization is not None:raise ValueError('nonlinear polarization requires actual midpoint')
        if entropy is not None: raise ValueError('nonlinear entropy needs actual tangent, not frozen pressure')
        # Return the exact matrices that would enter the midpoint solve.
        # A already includes matched source damping and receiver loss.
        # No separately fitted transfer operator, nor implicit material remap.
        return dict(M=M,A=A,force=external_force,initial=x0,n=n,
                    source=Pw,receiver=Rw,environment=Denv,material_drag=Hv,
                    velocity_trace=W, coupling=B, material_storage=Mv, material_exchange=Jv,
                    physical_admission=False)
    polar_result=None
    if polarization is not None and entropy is None:
        raise ValueError("polarization needs same nonlinear EOS")
    if polarization is not None and retain_pencil:
        raise ValueError("material-only pencil does not include polarization")
    if entropy is not None:
        if polarization is None:
            y,Eadv,entropy_data=entropy_midpoint(M,A,x0,n,W,G,N,E,volumes,c,theta,dref,dt,external_force=external_force,retain_force=retain_pencil)
        else:
            from solar_earth_p0_entropy import midpoint_polarized
            y,Eadv,entropy_data,polar_result=midpoint_polarized(
                M,A,x0,n,W,G,N,E,volumes,c,theta,dref,dt,
                external_force,polarization)
        mid=(x0+y)/2;v=mid[n:n+nvel];xm=mid[:n]
    else:
        scale=diags(1/np.sqrt(M.diagonal()));Ms=(scale@M@scale).tocsc();As=(scale@A@scale).tocsc();z=x0/scale.diagonal()
        y=scale@splu((Ms-dt*As/2).tocsc()).solve((Ms+dt*As/2)@z+dt*(scale@external_force));mid=(x0+y)/2;v=mid[n:n+nvel];xm=mid[:n]
    F=dt*(W@v).reshape(ne,k);current=L@(F@charge)/dt
    heat=np.array([dt*(v[3*k*i:3*k*(i+1)]@blocks[1][i]@v[3*k*i:3*k*(i+1)]) for i in range(nv)])
    if np.any(heat< -1e-12*max(np.max(abs(heat)),1e-300)): raise ValueError('negative drag heat')
    Pmid=N[:,:,None]*mass[None,:,None]*y[n:n+nvel].reshape(nv,k,3)
    tr=step(N,Pmid,U+heat if entropy is None else U,mass,charge,formation,elements,G,F,np.zeros((k,0)),np.zeros((nv,0)),np.zeros_like(P),np.zeros(nv),stable_mix=entropy is not None)
    if np.any(tr['N']<=0): raise ValueError('reopen depleted species')
    bound_charge=np.zeros_like(other)
    if polar_result is not None:
        T=csr_matrix(polarization["trace"])
        bound_charge=np.asarray(K.T@(T@(polar_result["state"]-np.asarray(polarization["state"],float)))).reshape(-1)
    other1=other+dt*(K.T@(source_force-D@xm))-bound_charge
    gauss=K.T@(S@(y[:n]-x))-C@((tr['N']-N)@charge)-(other1-other)
    field=.5*(y[:n]@(S@y[:n])-x@(S@x));kin=float(np.sum(kinetic(tr['N'],tr['P'],mass)-kinetic(N,P,mass)));thermal=float(np.sum(tr['U']-U));chemical=float(np.sum((tr['N']-N)@formation));loss=dt*(xm@(Denv@xm))
    work=float(dt*(xm@current));force_work=float(dt*(v@(B.T@xm)))
    frozen_kin=.5*(y[n:n+nvel]@(Mv@y[n:n+nvel])-x0[n:n+nvel]@(Mv@x0[n:n+nvel]))
    compression=0.;thermo_work=0.;density_error=0.
    if potential is not None:
        mu1=(alpha*(tr['N']-ref)).ravel()
        # Actual remapped inventories, not just the auxiliary state.
        compression=float(.5*((mu1+mu0)/alpha.ravel())@(mu1-mu0))
        thermo_work=float(-dt*(mid[n+nvel:]@(Z@v)))
        density_error=float(np.linalg.norm(mu1-y[n+nvel:]))
    heat_external=0.;entropy_external=0.
    if entropy is not None:
        # No lumped thermal pool in this branch. Remap only contributes mixing heat.
        mix=tr['U'];E1,ds=deposit_heat(tr['N'],Eadv,volumes,c,theta,dref,heat+mix)
        before_external=eos_energy(tr['N'],E1,volumes,c,theta,dref)
        if external_heat is not None:
            E1,dext=exchange_heat(tr['N'],E1,volumes,c,theta,dref,external_heat)
            heat_external=float(np.sum(external_heat));entropy_external=float(dext.sum())
        e1=eos_energy(tr['N'],E1,volumes,c,theta,dref);thermal=float(np.sum(e1-e0));thermo_work=entropy_data['work']
        entropy_data.update(entropy=E1,entropy_production=float(ds.sum()),entropy_advection_error=float(np.sum(Eadv-E)),internal_energy=e1,internal_change=thermal,heat_payment_error=float(np.sum(before_external-eos_energy(tr['N'],Eadv,volumes,c,theta,dref))-np.sum(heat+mix)),external_heat_J=heat_external,external_entropy=entropy_external,external_heat_error=float(np.sum(e1-before_external)-heat_external))
        tr['U']=np.zeros_like(U)
    control_by_species=dt*np.sum(v.reshape(nv,k,3)*external_force[n:n+nvel].reshape(nv,k,3),axis=2)
    control=float(control_by_species.sum())
    natural=0.;receiver=0.;useful=0.;outgoing=None
    if wave is not None:
        port=Pw.T@xm
        outgoing=incident-port
        # Signed wave work without subtracting two large squared norms.
        natural=float(dt*(port@(2*incident-port)))
        receiver=float(dt*(xm@(Rw@xm)));useful=eta*receiver
    controller_J=0.
    controller_outgoing=None
    if controller_port is not None:
        controller_trace=controller_port.T@xm
        controller_outgoing=controller_incident-controller_trace
        controller_J=float(dt*(controller_trace@(2*controller_incident-controller_trace)))
    if retain_pencil and controller is not None:
        raise ValueError("material-only pencil omits controller source port")
    if retain_pencil and entropy is None:raise ValueError('feedback trace requires entropy chart')
    pencil=dict(M=M,A=A,inventory=N.copy(),pre=x0.copy(),post=y.copy(),pressure_force=entropy_data['pressure_force'],external_force=external_force.copy(),endpoint=np.r_[y[:n],(tr['P']/(tr['N'][:,:,None]*mass[None,:,None])).ravel()]) if retain_pencil else None
    return dict(signed_material_work_J=control,material_work_by_species_J=control_by_species,midpoint_velocity=v.reshape(nv,k,3),external_heat_J=heat_external,external_entropy=entropy_external,natural_J=natural,controller_J=controller_J,controller_outgoing=controller_outgoing,
        receiver_J=receiver,useful_J=useful,parasitic_J=receiver-useful,outgoing=outgoing,entropy_data=entropy_data,compression_change=compression,thermo_work=thermo_work,density_error=density_error,state=y[:n],N=tr['N'],P=tr['P'],U=tr['U'],other=other1,transfer=F,work=work,force_work=force_work,drag_heat=float(heat.sum()),mixing_heat=float(tr['mixing_heat'].sum()),field_change=float(field),kinetic_change=kin,thermal_change=thermal,chemical_change=chemical,loss=float(loss),energy_error=float(field+kin+thermal+chemical+loss+compression+receiver-natural-controller_J-heat_external-control
          + (0. if polar_result is None else polar_result["storage_change_J"]+
             polar_result["relaxation_J"]-polar_result["modulation_work_J"])),frozen_material_error=float(frozen_kin+heat.sum()-work-thermo_work-control),gauss_error=float(np.linalg.norm(gauss)),current_error=float(np.linalg.norm(current-B@v)),momentum_remap_error=float(np.linalg.norm(tr['P'].sum(axis=0)-Pmid.sum(axis=0))),physical_admission=False,polarization_bound_charge=bound_charge,
        **({'polarization':polar_result} if polar_result is not None else {}),
        **({'pencil':pencil} if retain_pencil else {}))
