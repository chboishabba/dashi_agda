"""Reduced thin flux-tube MHD geometry -> planetary receiving state.

Classical linear shear-Alfven displacement energy, static background,
no flow/reconnection/compressional waves. Actual 3D equilibrium, upstream
solar-wind conversion, fieldline observation and causal convergence remain
independent. No antenna or frequency optimization.
"""
import sympy as S
import numpy as np
from itertools import product
from solar_earth_upstream_receiver_weld import fieldline_network,native_closed,native_target,zero
from solar_earth_coarse_finite_access import original,herm

def tube(segments,omega,mu,upper_ref=None,lower_ref=None):
    """Finite thin-tube string approximation, two force/velocity wave ports.
    Each segment has length m, area m², |B| T, density kg/m³,
    nonnegative parallel dashpot (force / relative velocity).
    Lumped nodal inertia; end masses are half segment masses.
    Magnetic flux B*A constant on this reduced tube. Positive real reference
    mechanical impedance in kg/s, not independently selected field gains.
    """
    w,mu=map(S.sympify,(omega,mu))
    if not segments or w.is_positive is not True or mu.is_positive is not True:
        raise ValueError('tube domain')
    n=len(segments);D=S.zeros(n+1,n);mass=[S.S.Zero]*(n+1);drag=mass.copy()
    Z=[];tensions=[];linear_mass=[];refs=[];flux=None
    for j,s in enumerate(segments):
        ell,A,B,rho,d,g=map(S.sympify,(s['length'],s['area'],s['B'],s['rho'],s.get('dashpot',0),s.get('drag_per_m',0)))
        if any(x.is_positive is not True for x in (ell,A,B,rho)) or any(x.is_nonnegative is not True for x in (d,g)):
            raise ValueError('segment domain')
        if flux is None:flux=A*B
        if not zero(A*B-flux):raise ValueError('flux correspondence')
        tension=B**2*A/mu;lm=rho*A;speed=S.sqrt(tension/lm);ref=S.sqrt(tension*lm)
        assert zero(speed-B/S.sqrt(mu*rho))
        D[j,j]=-1;D[j+1,j]=1
        # Force = (dashpot+tension/(i omega ell)) velocity difference.
        Z.append(S.cancel(1/(d+tension/(S.I*w*ell))))
        for k in (j,j+1):
            mass[k]+=lm*ell/2;drag[k]+=g*ell/2
        tensions.append(tension);linear_mass.append(lm);refs.append(ref)
    a=refs[0] if upper_ref is None else S.sympify(upper_ref)
    b=refs[-1] if lower_ref is None else S.sympify(lower_ref)
    if a.is_positive is not True or b.is_positive is not True:raise ValueError('wave reference')
    Bp=S.zeros(n+1,2);Bp[0,0]=S.sqrt(a);Bp[n,1]=S.sqrt(b)
    Y=S.diag(*[S.I*w*m+g for m,g in zip(mass,drag)])
    r=fieldline_network(D,S.diag(*Z),Y,Bp)
    return dict(r,flux=flux,tension=tensions,linear_mass=linear_mass,
                nodal_mass=mass,reference=(a,b),physical_admission=False)

def electric_reference(area,B,ya):
    """E=-v cross B0 for transverse ideal perturbation. Wave power
    z_ref*|v|²=A*ya*|E|² => mechanical reference A B² ya.
    ya is chosen electrical reference, not a fitted characteristic value."""
    A,B,Y=map(S.sympify,(area,B,ya))
    if any(x.is_positive is not True for x in (A,B,Y)):raise ValueError('reference chart')
    return A*B**2*Y

def energy_identity():
    """Local uniform background, transverse displacement wave:
    rho A v_t=T xi_ss, xi_t=v, tension T=B0² A/mu.
    derivative of kinetic+magnetic energy equals spatial derivative of
    T v xi_s. Negative sign is outgoing Poynting along +s."""
    z,t=S.symbols('z t',real=True);rho,A,B,mu=S.symbols('rho A B mu',positive=True)
    xi=S.Function('xi')(z,t);v=S.diff(xi,t);T=B**2*A/mu
    U=(rho*A*v**2+T*S.diff(xi,z)**2)/2
    flux=-T*v*S.diff(xi,z)
    assert zero((S.diff(U,t)+S.diff(flux,z)).subs(S.diff(xi,t,2),T/(rho*A)*S.diff(xi,z,2)))
    # E=-v x B0, delta B=B0 xi_s; exact axial flux.
    E=S.Matrix([0,B*v,0]);dB=S.Matrix([B*S.diff(xi,z),0,0])
    assert zero(A*E.cross(dB)[2]/mu-flux)

def angular_isometry(ns):
    """Native OCT26 quadrature and tangent chart; stack both tangent
    components with sqrt(weight). Numerical measure, not real patch area."""
    rows=[];sites=[];weights=[]
    for p in product((-1,0,1),repeat=3):
        k=sum(x!=0 for x in p)
        if not k:continue
        n=np.array(p,float)/np.sqrt(k);w={1:1/21,2:4/105,3:9/280}[k]
        e=np.eye(3)[np.argmin(abs(n))];e=e-(e@n)*n;e/=np.linalg.norm(e)
        frame=np.vstack((e,np.cross(n,e)))
        rows.append(np.sqrt(w)*frame@ns['angular'](n));sites.append(p);weights.append(w)
    Q=np.vstack(rows)
    if np.linalg.norm(Q.T@Q-np.eye(16))>1e-12:raise ValueError('angular metric')
    return Q,sites,np.array(weights)

def compress(T,Q,m):
    """Exact decomposition in numerical wave charts. Lower omitted modes
    are matched outgoing ports (no independent incoming waves); not
    silently heat. Return intrinsic loss and truncation radiation forms.
    """
    T,Q=np.asarray(T,complex),np.asarray(Q,complex);k,n=Q.shape
    if T.shape!=(m+k,m+k) or np.linalg.norm(Q.conj().T@Q-np.eye(n))>1e-12:
        raise ValueError('isometry chart')
    if np.linalg.eigvalsh(herm(np.eye(m+k)-T.conj().T@T))[0]<-1e-10:
        raise ValueError('nonpassive full scattering')
    W=np.zeros((m+k,m+n),complex);W[:m,:m]=np.eye(m);W[m:,m:]=Q
    Sred=W.conj().T@T@W;omitted=(np.eye(m+k)-W@W.conj().T)@T@W
    intrinsic=herm(W.conj().T@(np.eye(m+k)-T.conj().T@T)@W)
    truncation=omitted.conj().T@omitted
    if np.linalg.norm(np.eye(m+n)-Sred.conj().T@Sred-intrinsic-truncation)>1e-10:
        raise ValueError('mode reduction ledger')
    return dict(scattering=Sred,intrinsic=intrinsic,truncation=truncation,omitted=omitted)

def assemble(ns,tubes):
    """26 independent conditional fieldline tubes, each with two
    transverse polarizations and matched local E reference. No coupling
    across tubes in this approximation. Actual flux geometry/site
    correspondence must be supplied; this function does not infer it."""
    Q,sites,weights=angular_isometry(ns);k=Q.shape[0]
    if len(tubes)!=len(sites):raise ValueError('one tube per quadrature site')
    T=np.zeros((2*k,2*k),complex)
    for j,t in enumerate(tubes):
        a=np.asarray(t['scattering'],complex)
        if a.shape!=(2,2):raise ValueError('scalar tube scattering')
        for pol in (0,1):
            ids=[2*j+pol,k+2*j+pol]
            T[np.ix_(ids,ids)]=a
    return compress(T,Q,k)

def planetary(ns,f,assembly,u,dp=None,dh=None):
    """Native planet feedback with unresolved transverse mode leakage
    explicitly retained, not attributed to ionospheric absorption."""
    r=native_closed(ns,f,assembly['scattering'],u,dp,dh)
    u=np.asarray(u,complex)
    if u.ndim==1:u=u[:,None]
    a=r['internal_incident'];b=np.sqrt(ns['kappa'])*r['top_field']-a
    X=np.vstack((u,b))
    material=float(np.vdot(X,assembly['intrinsic']@X).real)
    missing=float(np.vdot(X,assembly['truncation']@X).real)
    if min(material,missing)<-1e-9*max(r['external_incident_W'],1e-30) or abs(material+missing-r['upstream_loss_W'])>1e-8*max(r['external_incident_W'],1e-30):
        raise ValueError('full angular ledger')
    return dict(r,upstream_material_loss_W=material,unresolved_outgoing_modes_W=missing)

def fixture():
    energy_identity()
    seg=dict(length=1,area=1,B=1,rho=1)
    t=tube([seg,seg],1,1)
    assert t['loss']==S.zeros(2)
    assert electric_reference(2,3,S.Rational(1,2))==9
    d=tube([dict(seg,dashpot=S.Rational(1,4)),seg],1,1)
    assert d['loss'].trace()>0
    try:tube([seg,dict(seg,area=2)],1,1)
    except ValueError:pass
    else:raise AssertionError('flux mismatch')
    ns=original();Q,sites,w=angular_isometry(ns)
    A=assemble(ns,[t]*len(sites));u=Q[:,0].astype(complex)
    # Normalized fixture frequency/geometry only; no chosen operating band.
    f=1/(2*np.pi);r=planetary(ns,f,A,u)
    z=native_target(ns,f,A['scattering'],u,r['top_field'])
    assert z['status']=='CONDITIONAL_WHOLE_FEEDBACK_REPLAY'
    assert abs(r['whole_residual_W'])<1e-8
    # Deliberate mismatch creates unresolved modes rather than free energy.
    A=assemble(ns,[d]+[t]*(len(sites)-1));r=planetary(ns,f,A,u)
    assert r['unresolved_outgoing_modes_W']>=0
    print('PASS flux-tube shear energy, geometric network, angular isometry and whole receiver feedback',flush=True)
if __name__=='__main__':fixture()
