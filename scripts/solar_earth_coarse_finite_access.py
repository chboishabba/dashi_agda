"""Whole coarse finite-aperture source access, SI conditional model.

Reuse original 16-mode spherical shell and seven-edge trace without
editing its historical byte-pinned checker. No physical admission.
"""
import numpy as np
import sympy as S
from pathlib import Path
from hashlib import sha1
from itertools import product
from scipy.optimize import brentq

DONOR='1a3a2df7892833ac4560d462c5d5843222767fff'

def original():
    p=Path(__file__).with_name('check_smith_filsinger_solar_si_covariance.py')
    raw=p.read_bytes()
    if sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()!=DONOR:
        raise ValueError('changed SI donor')
    # Same pinned declaration prefix as existing covariance replay owners.
    ns={}
    prefix,sep,_=raw.decode().partition('\nrows=[];maxledger=')
    if not sep:raise ValueError('SI donor prefix marker')
    exec(compile(prefix,str(p),'exec'),ns)
    return ns

def herm(A):return (A+A.conj().T)/2

def psd(A,tol=1e-10):
    A=herm(A)
    return np.linalg.eigvalsh(A)[0]>=-tol*max(np.linalg.norm(A,2),1e-30)

def solve_access(Z,V,C,limit):
    """V maps unit-power source amplitudes to SI port volts.
    C is source covariance in watts; current limit is RMS across ensemble.
    Single passive point-frequency matrix termination, same for all states.
    Exact dual formula, floating evaluation (not outward certified).
    """
    Z,V,C=map(lambda x:np.asarray(x,complex),(Z,V,C))
    R=herm(Z);n=len(R);I=np.eye(n)
    if (Z.shape!=(n,n) or V.shape[0]!=n or C.shape!=(V.shape[1],)*2
        or not psd(C) or np.linalg.eigvalsh(R)[0]<=0
        or not np.isfinite(limit) or limit<=0):raise ValueError('source/current domain')
    def at(lam):
        G=R+lam*I;J=np.linalg.solve(G,V)/2
        norm=float(np.trace(J@C@J.conj().T).real)
        dual=float(np.trace(C@V.conj().T@np.linalg.solve(G,V)).real/4+lam*limit**2)
        return J,norm,dual
    J,norm,dual=at(0.);lam=0.
    if norm>limit**2:
        hi=max(np.linalg.norm(R,2),np.linalg.norm(V,2)*np.sqrt(max(0.,np.trace(C).real))/limit,1e-30)
        while at(hi)[1]>limit**2:hi*=2
        # Keep feasible endpoint on the upper side of monotone root.
        lo=0.
        for _ in range(100):
            mid=(lo+hi)/2
            if at(mid)[1]>limit**2:lo=mid
            else:hi=mid
        lam=hi;J,norm,dual=at(lam)
    # Achieves constrained optimum for every input via same pointwise
    # conjugate matrix impedance. Not necessarily reciprocal or broadband.
    L=Z.conj().T+2*lam*I
    if not psd(L) or np.linalg.norm((Z+L)@J-V)>1e-9*max(np.linalg.norm(V),1e-30):
        raise ValueError('termination')
    H=herm(V.conj().T@J-J.conj().T@R@J)
    power=float(np.trace(H@C).real)
    scale=max(abs(dual),abs(power),1e-30)
    if norm>limit**2*(1+1e-10) or abs(dual-power)>1e-8*scale:
        raise ValueError('current or dual gap')
    return dict(J=J,L=L,H=H,power=power,dual=dual,current_sq=norm,lam=lam,
                reciprocal=bool(np.allclose(L,L.T,rtol=1e-10,atol=1e-12)))

def real_resistive_candidate(Z,V,C,limit):
    # Feasible same scalar resistor at all ports; no reactive cancellation
    # and no adaptation. Coarse positive witness in this circuit surrogate.
    I=np.eye(len(Z));scale=max(np.linalg.norm(Z,2),1e-30)
    # Scale large enough that ||J||_C <= limit for passive Z.
    min_r=np.sqrt(max(0.,np.trace(V@C@V.conj().T).real))/limit
    best=None
    for r in sorted(set([scale*10**(j/2) for j in range(-12,13)]+[max(scale,min_r)])):
        J=np.linalg.solve(Z+r*I,V)
        n=float(np.trace(J@C@J.conj().T).real)
        if n>limit**2*(1+1e-12):continue
        p=r*n
        if best is None or p>best['power']:best=dict(J=J,power=p,current_sq=n,resistance=r)
    if best is None:raise ValueError('missing feasible scalar resistor')
    return best

def finite_case(ns,f,area,aspect,angle,volume,limit,incident=1.):
    """Declared synthetic SI shell, equal mixture of three modes.
    Seven edges all included; loss is NOT part of exported useful work.
    volume is total conductor volume, allocated proportional to edge length.
    """
    if min(area,volume,limit,incident)<=0:raise ValueError('resource domain')
    A,B,C,D,Ss,Z,V=ns['shell'](f);T=ns['trace'](area,aspect,angle)
    kap=ns['kappa'];yg=ns['yg'];rad=ns['R']
    ell=rad*np.linalg.norm(T[:,:3],axis=1)/np.sqrt(1.5)
    if np.min(ell)<=0:raise ValueError('edge length')
    Rcu=np.diag(1.68e-8*ell*ell/(volume*ell/ell.sum()))
    # Incident amplitudes normalized to sqrt(W), not V/m or global mean.
    u=np.eye(16,dtype=complex)/np.sqrt(kap)
    cov=np.zeros((16,16),complex)
    for j in (0,1,3):cov[j,j]=incident/3
    v=V@u;vp=T@v;Zp=T@Z@T.T/kap;Ztot=Zp+Rcu
    unrestricted=solve_access(Ztot,vp,cov,limit)
    candidate=real_resistive_candidate(Ztot,vp,cov,limit)
    def expectation(Q):return float(np.trace(Q@cov).real)
    def ledger(sol):
        i=sol['J'];j=T.T@i/kap
        e=v-Z@j;h=-yg*e-j;e1=A@e+B@h;h1=C@e+D@h
        ref=expectation(kap*(e1-u).conj().T@(e1-u))
        sheet=expectation(kap*e1.conj().T@herm(Ss)@e1)
        ground=expectation(kap*yg*e.conj().T@e)
        radial=expectation(kap*herm(e.conj().T@h-e1.conj().T@h1))
        terminal=expectation(herm(i.conj().T@T@e))
        copper=expectation(i.conj().T@Rcu@i)
        useful=terminal-copper
        residual=incident-ref-sheet-ground-radial-copper-useful
        if (min(ref,sheet,ground,radial,copper,useful)<-1e-9*incident
            or abs(residual)>1e-8*incident
            or abs(useful-sol['power'])>1e-8*max(incident,abs(useful))):
            raise ValueError('same-boundary energy ledger')
        return dict(reflection_W=ref,ionosphere_W=sheet,soil_W=ground,radial_W=radial,
                    conductor_W=copper,useful_W=useful,residual_W=residual)
    upper=ledger(unrestricted);lower=ledger(candidate)
    if candidate['power']>unrestricted['dual']+1e-10*incident:raise ValueError('bracket')
    # Optimistic all-polarization ceiling ignoring current constraint but
    # retaining finite aperture and conductor losses; independent covariance.
    H=herm(vp.conj().T@np.linalg.solve(herm(Ztot),vp))/4
    ev=np.linalg.eigvalsh(H)
    if ev[0]<-1e-8 or ev[-1]>1+1e-8:raise ValueError('passive modal envelope')
    return dict(f_Hz=f,area_m2=area,aspect=aspect,angle_rad=angle,
        conductor_volume_m3=volume,edge_length_m=float(ell.sum()),current_limit_A=limit,
        incident_W=incident,passive_resistive_candidate_W=candidate['power'],
        conditional_complex_outer_W=unrestricted['dual'],pointwise_matched_W=unrestricted['power'],
        all_polarization_outer_fraction=float(ev[-1]),covariance_outer_fraction=unrestricted['dual']/incident,
        current_rms_A=np.sqrt(unrestricted['current_sq']),termination_reciprocal=unrestricted['reciprocal'],
        resistive_load_ohm=candidate['resistance'],dual_gap_W=unrestricted['dual']-unrestricted['power'],
        upper_ledger=upper,lower_ledger=lower,
        reverse_targets=[inverse_current_limited(Ztot,vp,cov/incident,limit,y) for y in (.001,1.,1000.,1e6)],
        physical_admission=False)

def inverse_current_limited(Z,V,Cunit,limit,target,cost=0.):
    """Minimum incident W for specified net W on one fixed covariance ray.

    Returns a dual necessary bound and a feasible point-frequency passive
    matrix-load witness, plus a simple real resistor witness. All float,
    fixed linear impedance (no saturation except ensemble current cap).
    No claimed global environmental or hardware feasibility.
    """
    Z,V,Cunit=map(lambda x:np.asarray(x,complex),(Z,V,Cunit))
    R=herm(Z);I=np.eye(len(R));Y=float(target+cost)
    if target<0 or cost<0 or limit<=0 or not np.isfinite([Y,limit]).all():
        raise ValueError('target domain')
    if not psd(Cunit) or abs(np.trace(Cunit).real-1)>1e-10 or np.linalg.eigvalsh(R)[0]<=0:
        raise ValueError('unit covariance or impedance')
    if Y==0:return dict(target_W=target,cost_W=cost,dual_min_incident_W=0.,
                        matrix_incident_W=0.,resistive_incident_W=0.)
    def at(lam):
        J=np.linalg.solve(R+lam*I,V)/2
        n=float(np.trace(J@Cunit@J.conj().T).real)
        p=float(np.trace((J.conj().T@(R+2*lam*I)@J)@Cunit).real)
        h=float(np.trace(V.conj().T@J@Cunit).real/2)
        return J,n,p,h
    J,n,p,h=at(0.);lam=0.
    if p<=0 or n<=0:return dict(target_W=target,cost_W=cost,status='DARK_COVARIANCE_RAY')
    if Y*n>limit**2*p:
        lo=0.;hi=max(Y/(2*limit**2),np.linalg.norm(R,2))
        # p/n is weighted mean eig(R)+2 lambda, monotone increasing.
        for _ in range(100):
            mid=(lo+hi)/2;_,nm,pm,_=at(mid)
            if Y*nm>limit**2*pm:lo=mid
            else:hi=mid
        lam=hi;J,n,p,h=at(lam)
    P=Y/p
    dual=max(0.,(Y-lam*limit**2)/h)
    if P*n>limit**2*(1+1e-9) or abs(P-dual)>1e-8*P:
        raise ValueError('inverse KKT gap')
    # L=Z^H+2lambda I simultaneously realizes J at all source states.
    L=Z.conj().T+2*lam*I
    if not psd(L) or np.linalg.norm((Z+L)@J-V)>1e-9*max(np.linalg.norm(V),1e-30):
        raise ValueError('inverse termination')
    # With real load rI, power=r*current_sq; r>=Y/I² is sufficient.
    floor=Y/limit**2;scale=max(np.linalg.norm(Z,2),floor)
    best=None
    for r in sorted(set([floor]+[max(floor,scale*10**(j/2)) for j in range(-12,13)])):
        K=np.linalg.solve(Z+r*I,V);n0=float(np.trace(K@Cunit@K.conj().T).real)
        if n0<=0:continue
        req=Y/(r*n0)
        if req*n0>limit**2*(1+1e-10):raise ValueError('resistor current')
        if best is None or req<best[0]:best=(req,r)
    if best is None or best[0]<dual*(1-1e-8):raise ValueError('inverse bracket')
    return dict(target_W=target,cost_W=cost,dual_min_incident_W=dual,matrix_incident_W=P,
                resistive_incident_W=best[0],resistive_load_ohm=best[1],
                matrix_current_rms_A=float(np.sqrt(P*n)),matrix_lambda_ohm=lam,
                physical_admission=False)

def reverse_required_source(fraction,target,cost=0):
    """Only fixed linear fraction, no active current ceiling scaling.
    Current-limited cases need fresh optimization at required input."""
    fraction,target,cost=map(S.Rational,(fraction,target,cost))
    if not 0<=fraction<=1 or target<0 or cost<0:raise ValueError('work domain')
    return None if fraction==0 and target+cost>0 else (target+cost)/fraction if fraction else S.S.Zero

def covariance_dual(H,M,Y,D,lam,cap,eta):
    """Exact rational complex dual inequality with Frobenius noise ball.
    tr(C)<=cap, ||M C M^H-Y||_F<=eta. Requires admitted observation.
    Refuse non-PSD residual; no synthetic observation promoted.
    """
    H,M,Y,D=map(S.Matrix,(H,M,Y,D));lam,cap,eta=map(S.Rational,(lam,cap,eta))
    if min(lam,cap,eta)<0 or H!=H.H or Y!=Y.H or D!=D.H:raise ValueError('dual domain')
    slack=lam*S.eye(H.rows)+M.H*D*M-H
    if slack.is_positive_semidefinite is not True:raise ValueError('dual PSD not verified')
    return S.simplify(lam*cap+S.trace(D*Y)+eta*S.sqrt(S.trace(D.H*D)))

def fixture():
    # Exact dual and current ceiling with an actual same-frequency load.
    Z=np.array([[2,1j],[-1j,3]],complex)+1j*np.eye(2)
    V=np.eye(2);C=np.eye(2)/2
    a=solve_access(Z,V,C,.1);b=real_resistive_candidate(Z,V,C,.1)
    assert a['lam']>0 and b['power']<=a['dual']+1e-12
    a=solve_access(Z,V,C,10.);assert a['lam']==0
    z=inverse_current_limited(np.array([[1.]]),np.array([[1.]]),np.array([[1.]]),.1,1.)
    assert abs(z['matrix_incident_W']-102.01)<1e-8 and abs(z['dual_min_incident_W']-102.01)<1e-8
    z=inverse_current_limited(np.array([[1.]]),np.array([[1.]]),np.array([[1.]]),10.,1.)
    assert abs(z['matrix_incident_W']-4)<1e-10
    assert reverse_required_source(S.Rational(1,100),1)==100
    assert reverse_required_source(0,1) is None
    assert covariance_dual(S.diag(2,1),S.Matrix([[1,0]]),S.Matrix([[S.Rational(1,2)]]),S.Matrix([[1]]),1,1,0)==S.Rational(3,2)
    print('PASS finite access current/termination and exact covariance dual controls',flush=True)
