"""Ideal-gas reference entropy chart; no calibrated plasma EOS or transport."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.sparse import bmat,csr_matrix,diags,kron
from scipy.sparse.linalg import splu


def energy(N,E,V,c,theta,ref):
    if np.any(N<=0): raise ValueError('positive inventory')
    u=c*N*theta*np.exp((np.log(N/(V[:,None]*ref))+E/N)/c)
    if not np.isfinite(u).all() or np.any(u<=0): raise ValueError('positive EOS energy')
    return u



def energy_directional(N,E,V,c,theta,ref,dN,dE):
    """Exact pointwise EOS energy directional derivative at positive N.
    Does not differentiate the nonlinear AVF midpoint/secant correction.
    """
    N,E,dN,dE=map(lambda a:np.asarray(a,float),(N,E,dN,dE))
    if dN.shape!=N.shape or dE.shape!=E.shape or E.shape!=N.shape:
        raise ValueError("EOS tangent support")
    U=energy(N,E,V,c,theta,ref)
    c=np.asarray(c,float)
    return U*((1.+1./c-E/(c*N))*dN/N+dE/(c*N))


def local_intensives_directional(N,E,V,c,theta,ref,dN,dE):
    """Chemical and thermal effort plus their analytic local derivatives.
    For the actual midpoint AVF gradient use gradient(), which includes
    a separate secant correction; this is not its complete derivative.
    """
    N,E,dN,dE=map(lambda a:np.asarray(a,float),(N,E,dN,dE))
    U=energy(N,E,V,c,theta,ref);dU=energy_directional(N,E,V,c,theta,ref,dN,dE)
    c=np.asarray(c,float)
    A=1.+1./c-E/(c*N);B=U/N
    dB=dU/N-U*dN/(N*N)
    dA=-dE/(c*N)+E*dN/(c*N*N)
    return dict(chemical=B*A,temperature=B/c,
                dchemical=dB*A+B*dA,dtemperature=dB/c,
                energy=U,denergy=dU)


def gradient(N,E,V,c,theta,ref,dN,dE):
    """AVF plus per-cell secant correction; use increment log ratio for stability."""
    u=energy(N,E,V,c,theta,ref);mu=np.zeros_like(N);t=mu.copy()
    nodes,weights=leggauss(8)
    for a,w in zip((nodes+1)/2,weights/2):
        n=N+a*dN;e=E+a*dE;h=energy(n,e,V,c,theta,ref)
        mu+=w*h/n*(1+1/c-e/(c*n));t+=w*h/(c*n)
    if np.any(N+dN<=0): raise ValueError('positive EOS endpoint')
    delta=u*np.expm1((1+1/c)*np.log1p(dN/N)+(dE-E*dN/N)/(c*(N+dN)))
    norm=dN*dN+dE*dE
    # The exact AVF integral already has the discrete-gradient identity.
    # Its finite eight-node quadrature needs a secant correction only when
    # that correction is numerically resolvable. At vanishing increments
    # subtracting nearly identical tiny quantities corrupts the force.
    active=norm>64*np.finfo(float).eps*(N*N+E*E)
    corr=np.divide(delta-mu*dN-t*dE,norm,out=np.zeros_like(norm),where=active)
    return mu+corr*dN,t+corr*dE,delta


def gradient_directional(N,E,V,c,theta,ref,dn,de,dN,dE,ddn,dde):
    """Analytic directional derivative of the ACTUAL AVF-plus-secant gradient.

    All six direction arrays use the same material frame. The existing
    eight-node quadrature is differentiated node by node. The secant
    correction is differentiated on its resolved branch; on the small-step
    branch the forward algorithm sets it to zero too. No smoothness claim
    is made on the cutoff boundary or through depleted inventories.
    """
    N,E,dn,de,dN,dE,ddn,dde=map(lambda x:np.asarray(x,float),
                                (N,E,dn,de,dN,dE,ddn,dde))
    if not all(z.shape==N.shape for z in (E,dn,de,dN,dE,ddn,dde)):
        raise ValueError("AVF direction shape")
    if np.any(N<=0) or np.any(N+dn<=0):
        raise ValueError("positive AVF segment")
    u=energy(N,E,V,c,theta,ref)
    du=energy_directional(N,E,V,c,theta,ref,dN,dE)
    mu=np.zeros_like(N);t=mu.copy();dmu=mu.copy();dt=mu.copy()
    nodes,weights=leggauss(8)
    c=np.asarray(c,float)
    for a,w in zip((nodes+1)/2,weights/2):
        ni=N+a*dn;ei=E+a*de
        dni=dN+a*ddn;dei=dE+a*dde
        ui=energy(ni,ei,V,c,theta,ref)
        dui=ui*((1+1/c-ei/(c*ni))*dni/ni+dei/(c*ni))
        ratio=ui/ni;dratio=dui/ni-ui*dni/(ni*ni)
        factor=1+1/c-ei/(c*ni)
        dfactor=-dei/(c*ni)+ei*dni/(c*ni*ni)
        mu+=w*ratio*factor
        t+=w*ratio/c
        dmu+=w*(dratio*factor+ratio*dfactor)
        dt+=w*dratio/c
    lr=(1+1/c)*np.log1p(dn/N)+(de-E*dn/N)/(c*(N+dn))
    dlr=(1+1/c)*((dN+ddn)/(N+dn)-dN/N)+(
        (dE+dde)/(N+dn)-(E+de)*(dN+ddn)/(N+dn)**2
        -dE/N+E*dN/N**2)/c
    delta=u*np.expm1(lr)
    ddelta=du*np.expm1(lr)+(u+delta)*dlr
    norm=dn*dn+de*de
    active=norm>64*np.finfo(float).eps*(N*N+E*E)
    residual=delta-mu*dn-t*de
    dresidual=ddelta-dmu*dn-mu*ddn-dt*de-t*dde
    dnorm=2*(dn*ddn+de*dde)
    corr=np.divide(residual,norm,out=np.zeros_like(norm),where=active)
    dcorr=np.divide(dresidual-corr*dnorm,norm,
                    out=np.zeros_like(norm),where=active)
    return dmu+dcorr*dn+corr*ddn,dt+dcorr*de+corr*dde


def midpoint(M,A,x0,n,W,G,N,E,V,c,theta,ref,dt,external_force=None,retain_force=False):
    """Frozen centered specific entropy trace; exact work to nonlinear tolerance.
    Not an entropy-stable continuum discretization. Reject failed iteration.
    """
    nv,k=N.shape;ne=len(G);nv3=nv*k*3
    Z=kron(csr_matrix(G.T),csr_matrix(np.eye(k)),format='csr')@W
    s=E/N;sedge=(s[np.argmin(G,axis=1)]+s[np.argmax(G,axis=1)])/2
    Zs=kron(csr_matrix(G.T),csr_matrix(np.eye(k)),format='csr')@diags(sedge.ravel())@W
    scale=diags(1/np.sqrt(M.diagonal()));Ms=(scale@M@scale).tocsc();As=(scale@A@scale).tocsc();z=x0/scale.diagonal()
    fac=splu((Ms-dt*As/2).tocsc());rhs=(Ms+dt*As/2)@z
    if external_force is not None:
        external_force=np.asarray(external_force,float)
        if external_force.shape!=x0.shape or not np.isfinite(external_force).all():
            raise ValueError('external force support')
        rhs+=dt*(scale@external_force)
    dn=np.zeros_like(N);de=dn.copy()
    for iteration in range(50):
        mu,t,delta=gradient(N,E,V,c,theta,ref,dn,de)
        # Difference before trace transpose: algebraically identical to
        # -Z.T@mu - Zs.T@t; constant cell potentials cancel exactly.
        force=np.r_[np.zeros(n),-W.T@(G@mu+sedge*(G@t)).ravel()]
        y=scale@fac.solve(rhs+dt*(scale@force));v=(y[n:]+x0[n:])/2
        dn1=dt*(Z@v).reshape(nv,k);de1=dt*(Zs@v).reshape(nv,k)
        err=max(np.linalg.norm(dn1-dn),np.linalg.norm(de1-de));size=max(np.linalg.norm(dn1),np.linalg.norm(de1),1e-30)
        if err<=1e-11*size:
            return y,E+de1,dict(iterations=iteration+1,relative_fixed_point=float(err/size),work=float(dt*(v@force[n:])),entropy_increment=de1,density_increment=dn1,internal_increment=float(delta.sum()),**({'pressure_force':force.copy()} if retain_force else {}))
        dn,de=dn1,de1
    raise ValueError('nonlinear entropy midpoint did not converge')


def midpoint_directional(M,A,x0,n,W,G,N,E,V,c,theta,ref,dt,
                         external_force,dM,dA,dx0,dW,dN,dE,dexternal_force):
    """Implicit directional tangent of the SAME nonlinear entropy midpoint.

    The local material pencil and its derivative come from the original
    Maxwell/multifluid owner; W and dW use the original oriented edges.
    Includes d(E/N), density/entropy transport, AVF+secant pressure and
    cross-coupled midpoint response. This is a single-step pre-remap
    derivative; donor remapping, irreversible heat and external heat follow
    in the existing material transport owners. Require positive inventory,
    fixed face incidence, and convergence of BOTH implicit solves.
    """
    M,A,dM,dA=map(csr_matrix,(M,A,dM,dA))
    W,dW=map(csr_matrix,(W,dW))
    G=np.asarray(G,float)
    x0,dx0=map(lambda z:np.asarray(z,float),(x0,dx0))
    N,E,dN,dE=map(lambda z:np.asarray(z,float),(N,E,dN,dE))
    external_force,dexternal_force=map(lambda z:np.asarray(z,float),
                                      (external_force,dexternal_force))
    nv,k=N.shape; ne=len(G);nv3=nv*k*3
    if (dx0.shape!=x0.shape or external_force.shape!=x0.shape or
        dexternal_force.shape!=x0.shape or dN.shape!=N.shape or
        dE.shape!=E.shape or W.shape!=(ne*k,nv3) or
        dW.shape!=W.shape or G.shape!=(ne,nv) or
        M.shape!=(len(x0),len(x0)) or A.shape!=M.shape or
        dM.shape!=M.shape or dA.shape!=M.shape or
        n+nv3!=len(x0)):
        raise ValueError("implicit entropy tangent support")
    y,E1,primal=midpoint(M,A,x0,n,W,G,N,E,V,c,theta,ref,dt,
                         external_force=external_force,retain_force=True)
    s=E/N
    ds=(dE-s*dN)/N
    tails=np.argmin(G,axis=1);heads=np.argmax(G,axis=1)
    sedge=(s[tails]+s[heads])/2
    dsedge=(ds[tails]+ds[heads])/2
    incidence=kron(csr_matrix(G.T),csr_matrix(np.eye(k)),format="csr")
    Z=incidence@W
    dZ=incidence@dW
    Zs=incidence@diags(sedge.ravel())@W
    dZs=incidence@(diags(dsedge.ravel())@W+diags(sedge.ravel())@dW)
    vmid=(x0[n:]+y[n:])/2
    dn=dt*(Z@vmid).reshape(nv,k)
    de=dt*(Zs@vmid).reshape(nv,k)
    mu,t,_=gradient(N,E,V,c,theta,ref,dn,de)
    face=G@mu+sedge*(G@t)
    scale=diags(1/np.sqrt(M.diagonal()))
    Q=M-dt*A/2
    B=M+dt*A/2
    fac=splu((scale@Q@scale).tocsc())
    common=B@dx0+dt*dexternal_force+dM@(x0-y)+(dt/2)*dA@(x0+y)

    def pressure_tangent(dy):
        dv=(dx0[n:]+dy[n:])/2
        ddn=dt*(dZ@vmid+Z@dv).reshape(nv,k)
        dde=dt*(dZs@vmid+Zs@dv).reshape(nv,k)
        dmu,dtforce=gradient_directional(
            N,E,V,c,theta,ref,dn,de,dN,dE,ddn,dde)
        dface=G@dmu+dsedge*(G@t)+sedge*(G@dtforce)
        pressure=np.r_[np.zeros(n),
                      -dW.T@face.ravel()-W.T@dface.ravel()]
        return pressure,ddn,dde
    dy=np.zeros_like(x0)
    for iteration in range(80):
        pressure,ddn,dde=pressure_tangent(dy)
        nxt=scale@fac.solve(scale@(common+dt*pressure))
        if not np.isfinite(nxt).all():
            raise ValueError("nonfinite implicit tangent")
        err=np.linalg.norm(nxt-dy)
        dy=nxt
        if err<=1e-10*max(np.linalg.norm(dy),1e-22):
            break
    else:
        raise ValueError("implicit entropy tangent did not converge")
    pressure,ddn,dde=pressure_tangent(dy)
    residual=np.linalg.norm(Q@dy-common-dt*pressure)
    return dict(primal=y,entropy=E1,derivative=dy,
                density_increment_tangent=ddn,
                entropy_increment_tangent=dde,
                entropy_endpoint_tangent=dE+dde,
                pressure_tangent=pressure,
                iterations=iteration+1,linear_residual=float(residual),
                secant_active_count=int(np.count_nonzero(
                    dn*dn+de*de>64*np.finfo(float).eps*(N*N+E*E))),
                physical_admission=False,remap_included=False,
                analytical_tangent_on_selected_branch=True)



def midpoint_polarized(M,A,x0,n,W,G,N,E,V,c,theta,ref,dt,
                       external_force,constitutive):
    """Power-conjugate original nonlinear dispersive memory and entropy solve.

    Uses the existing nonlinear midpoint at each constitutive iteration.
    The shared signed trace T removes T*(p1-p0) from electromagnetic
    displacement and uses T.T * midpoint_field as material effort.
    Switching work is charged explicitly, never hidden as natural work.
    """
    from scipy.optimize import root
    T=csr_matrix(constitutive["trace"])
    p0=np.asarray(constitutive["state"],float)
    a0=np.asarray(constitutive["a0"],float)
    a1=np.asarray(constitutive["a1"],float)
    eta=np.asarray(constitutive["eta"],float)
    beta=np.asarray(constitutive["beta"],float)
    m=len(p0)
    if (T.shape!=(n,m) or any(z.shape!=(m,) for z in (a0,a1,eta,beta))
        or np.any(a0<=0) or np.any(a1<=0) or np.any(eta<=0)
        or np.any(beta<0) or not all(np.isfinite(z).all() for z in
        (p0,a0,a1,eta,beta,T.data))):
        raise ValueError("positive causal material support")
    external_force=np.asarray(external_force,float)
    if external_force.shape!=x0.shape or not np.isfinite(external_force).all():
        raise ValueError("coupled force support")
    def energy_p(p,a):
        return float(np.sum(a*p*p/2+beta*p**4/4))
    def solve_field(p):
        backreaction=np.r_[np.asarray(T@(p-p0))/dt,
                            np.zeros(len(x0)-n)]
        return midpoint(M,A,x0,n,W,G,N,E,V,c,theta,ref,dt,
                        external_force=external_force-backreaction)
    def residual(p):
        y,_,_=solve_field(p)
        em=(x0[:n]+y[:n])/2
        grad=(a0+a1)*(p0+p)/4+beta*(p0+p)*(p0*p0+p*p)/4
        return eta*(p-p0)/dt+grad-T.T@em
    sol=root(residual,p0,method="hybr",options={"xtol":1e-11})
    if not np.isfinite(sol.x).all():
        raise ValueError("nonfinite coupled polarization")
    p1=sol.x
    res=residual(p1)
    y,Eadv,data=solve_field(p1)
    dp=p1-p0
    em=(x0[:n]+y[:n])/2
    effort=np.asarray(T.T@em).reshape(-1)
    switch=float(np.dot(a1-a0,(p0*p0+p1*p1)/4))
    relaxation=float(np.dot(eta,dp*dp)/dt)
    storage=energy_p(p1,a1)-energy_p(p0,a0)
    exchange=float(np.dot(effort,dp))
    balance=float(storage-exchange+relaxation-switch)
    scale=max(np.linalg.norm(effort),np.linalg.norm(eta*dp/dt),
              np.linalg.norm((a0+a1)*(p0+p1)/4),1e-30)
    if np.linalg.norm(res)>1e-8*scale+1e-12 or abs(balance)>1e-9*max(
            abs(storage),abs(exchange),abs(relaxation),abs(switch),1e-25):
        raise ValueError("coupled nonlinear polarization not converged")
    return y,Eadv,data,dict(state=p1,storage_change_J=storage,
        modulation_work_J=switch,relaxation_J=relaxation,
        field_to_polarization_J=exchange,
        equation_residual=float(np.linalg.norm(res)),
        energy_identity_error_J=balance,
        power_conjugate_trace=True,physical_admission=False)



def midpoint_polarized_directional(M,A,x0,n,W,G,N,E,V,c,theta,ref,dt,
                                   external_force,constitutive,
                                   dM,dA,dx0,dW,dN,dE,dexternal_force,
                                   dp0,da0,da1,deta=None,dbeta=None):
    """Derivative of the shared nonlinear material root through the actual
    implicit Maxwell/entropy midpoint, on the admitted positive branch."""
    M,A,dM,dA=map(csr_matrix,(M,A,dM,dA))
    W,dW=map(csr_matrix,(W,dW))
    x0,dx0=map(lambda x:np.asarray(x,float),(x0,dx0))
    N,E,dN,dE=map(lambda x:np.asarray(x,float),(N,E,dN,dE))
    p0,a0,a1,eta,beta=map(lambda k:np.asarray(constitutive[k],float),
                             ("state","a0","a1","eta","beta"))
    dp0,da0,da1=map(lambda x:np.asarray(x,float),(dp0,da0,da1))
    deta=np.zeros_like(p0) if deta is None else np.asarray(deta,float)
    dbeta=np.zeros_like(p0) if dbeta is None else np.asarray(dbeta,float)
    m=len(p0);T=csr_matrix(constitutive["trace"])
    if T.shape!=(n,m) or any(z.shape!=(m,) for z in
           (a0,a1,eta,beta,dp0,da0,da1,deta,dbeta)):
        raise ValueError("same constitutive tangent frame")
    y,Eadv,_,polar=midpoint_polarized(
        M,A,x0,n,W,G,N,E,V,c,theta,ref,dt,
        external_force,constitutive)
    p1=polar["state"];dp=p1-p0
    eff=np.asarray(external_force,float)-np.r_[
        np.asarray(T@dp)/dt,np.zeros(len(x0)-n)]
    base=midpoint_directional(M,A,x0,n,W,G,N,E,V,c,theta,ref,dt,
        eff,dM,dA,dx0,dW,dN,dE,dexternal_force)
    if np.linalg.norm(base["primal"]-y)>1e-9*max(np.linalg.norm(y),1e-20):
        raise ValueError("polarized tangent primal mismatch")
    cols=[];ecols=[]
    for j in range(m):
        one=np.zeros(m);one[j]=1.
        response=midpoint_directional(
            M,A,x0,n,W,G,N,E,V,c,theta,ref,dt,
            eff,csr_matrix(M.shape),csr_matrix(A.shape),
            np.zeros_like(x0),csr_matrix(W.shape),
            np.zeros_like(N),np.zeros_like(E),
            np.r_[-np.asarray(T@one)/dt,np.zeros(len(x0)-n)])
        cols.append(response["derivative"])
        ecols.append(response["entropy_endpoint_tangent"].ravel())
    B=np.column_stack(cols);BE=np.column_stack(ecols)
    g0=(a0+a1)/4+beta*(3*p0*p0+2*p0*p1+p1*p1)/4
    g1=(a0+a1)/4+beta*(p0*p0+2*p0*p1+3*p1*p1)/4
    coupling=np.asarray(T.T@B[:n,:])
    jac=np.diag(eta/dt+g1)-coupling/2
    rhs=(eta/dt-g0)*dp0-coupling@dp0/2
    rhs-=(da0+da1)*(p0+p1)/4+deta*dp/dt
    rhs-=dbeta*(p0+p1)*(p0*p0+p1*p1)/4
    rhs+=np.asarray(T.T@(dx0[:n]+base["derivative"][:n]))/2
    dp1=np.linalg.solve(jac,rhs)
    dy=base["derivative"]+B@(dp1-dp0)
    dEadv=base["entropy_endpoint_tangent"]+(
        BE@(dp1-dp0)).reshape(E.shape)
    mid=(x0[:n]+y[:n])/2
    dmid=(dx0[:n]+dy[:n])/2
    effort=np.asarray(T.T@mid)
    deffort=np.asarray(T.T@dmid)
    dmod=float(np.sum((da1-da0)*(p0*p0+p1*p1)/4+
                       (a1-a0)*(p0*dp0+p1*dp1)/2))
    drelax=float(np.sum(deta*dp*dp/dt+2*eta*dp*(dp1-dp0)/dt))
    dstore=float(np.sum(.5*da1*p1*p1+a1*p1*dp1+beta*p1**3*dp1+
        dbeta*p1**4/4-.5*da0*p0*p0-a0*p0*dp0-beta*p0**3*dp0-dbeta*p0**4/4))
    dexchange=float(np.dot(deffort,dp)+np.dot(effort,dp1-dp0))
    error=float(dstore-dexchange+drelax-dmod)
    residual=float(np.linalg.norm(jac@dp1-rhs))
    if not all(np.isfinite(z).all() for z in (dy,dp1)) or residual>1e-9*max(np.linalg.norm(rhs),1e-24):
        raise ValueError("polarization tangent failed")
    return dict(primal=y,entropy=Eadv,polarization=polar,
        derivative=dy,entropy_endpoint_tangent=dEadv,dpolarization=dp1,
        dmodulation_work_J=dmod,drelaxation_J=drelax,
        dstorage_J=dstore,dfield_to_polarization_J=dexchange,
        differentiated_energy_identity_error_J=error,
        root_tangent_residual=residual,physical_admission=False,
        root_branch_certified=False)


def deposit_heat(N,E,V,c,theta,ref,heat):
    """Distribute cell heat by positive species heat-capacity weights."""
    if not np.isfinite(heat).all() or np.any(heat<0): raise ValueError('nonnegative irreversible heat')
    u=energy(N,E,V,c,theta,ref);cap=c*N;share=heat[:,None]*cap/cap.sum(1)[:,None]
    dE=cap*np.log1p(share/u)
    return E+dE,dE


def exchange_heat(N,E,V,c,theta,ref,heat):
    """Explicit signed external heat per cell/species in this EOS chart.
    Positive internal energy required. No actuator, reservoir or cost assumed.
    Inverse of energy at fixed inventory, not an invented entropy sink.
    """
    u=energy(N,E,V,c,theta,ref);heat=np.asarray(heat,float)
    if heat.shape!=u.shape or not np.isfinite(heat).all() or np.any(u+heat<=0):
        raise ValueError('external heat outside EOS domain')
    dE=c*N*np.log1p(heat/u)
    return E+dE,dE


def exchange_heat_directional(N,E,V,c,theta,ref,heat,dN,dE,dheat):
    """Directional derivative of the original signed EOS heat exchange."""
    N,E,heat,dN,dE,dheat=map(lambda z:np.asarray(z,float),
                              (N,E,heat,dN,dE,dheat))
    u=energy(N,E,V,c,theta,ref)
    du=energy_directional(N,E,V,c,theta,ref,dN,dE)
    if heat.shape!=u.shape or dheat.shape!=u.shape or np.any(u+heat<=0):
        raise ValueError("heat tangent outside EOS")
    cap=np.asarray(c,float)*N
    dcap=np.asarray(c,float)*dN
    log=np.log1p(heat/u)
    delta=cap*log
    ddelta=dcap*log+cap*(dheat-heat*du/u)/(u+heat)
    return E+delta,dE+ddelta


def deposit_heat_directional(N,E,V,c,theta,ref,heat,dN,dE,dheat):
    """Directional derivative of positive heat-capacity mixing deposit."""
    N,E,heat,dN,dE,dheat=map(lambda z:np.asarray(z,float),
                              (N,E,heat,dN,dE,dheat))
    if heat.shape!=(len(N),) or dheat.shape!=heat.shape or np.any(heat<0):
        raise ValueError("nonnegative material heating")
    cap=np.asarray(c,float)*N
    dcap=np.asarray(c,float)*dN
    C=cap.sum(axis=1)[:,None]
    dC=dcap.sum(axis=1)[:,None]
    weight=cap/C
    dweight=(dcap-weight*dC)/C
    share=heat[:,None]*weight
    dshare=dheat[:,None]*weight+heat[:,None]*dweight
    return exchange_heat_directional(N,E,V,c,theta,ref,share,
                                     dN,dE,dshare)


def reverse_heat(N,E,target,V,c,theta,ref):
    """Necessary and sufficient chart heat for fixed-N entropy target.
    Does not assert attainable heat transfer, duration, or energy cost.
    """
    target=np.asarray(target,float)
    if target.shape!=E.shape or not np.isfinite(target).all():
        raise ValueError('entropy target support')
    u=energy(N,E,V,c,theta,ref)
    q=u*np.expm1((target-E)/(c*N))
    if not np.isfinite(q).all() or np.any(u+q<=0):
        raise ValueError('unresolved reverse heat')
    return q
