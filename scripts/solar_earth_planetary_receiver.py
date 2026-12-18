"""Receiver-first planetary boundary: no excitation antenna or load selected.

Exact rational modal admission and inverse state conditions; native low-order
spherical radial donor with spatial Pedersen/Hall perturbations. Incident
boundary is magnetosphere-to-ionosphere, NOT the upstream solar-wind cap.
No physical admission, actuator prescription, or frequency optimization.
"""
import sympy as S
import numpy as np
from itertools import product
from solar_earth_coarse_finite_access import original,herm,psd

def exact_receiver(Ya,Ysheet,Ybelow,a):
    """RMS effort amplitudes, one common power pairing. Ya Hermitian SPD.
    Ybelow represents natural planetary continuation, not a useful load.
    """
    A,B,D,a=map(S.Matrix,(Ya,Ysheet,Ybelow,a))
    n=A.rows
    if any(x.shape!=(n,n) for x in (A,B,D)) or a.rows!=n:
        raise ValueError('modal chart')
    if A!=A.H or A.is_positive_definite is not True:
        raise ValueError('incident metric')
    if any(((x+x.H)/2).is_positive_semidefinite is not True for x in (B,D)):
        raise ValueError('passive receiving state')
    E=(A+B+D).inv()*2*A*a
    reflected=E-a
    def form(X,Y):return S.simplify(S.trace(X.H*Y*X).as_real_imag()[0])
    incident=form(a,A);out=form(reflected,A)
    sheet=form(E,B);below=form(E,D)
    assert S.simplify(incident-out-sheet-below)==0
    return dict(field=E,reflection=reflected,incident=incident,reflected=out,
                admitted=incident-out,sheet_heat=sheet,lower_inward=below,
                physical_admission=False)

def required_sheet(Ya,Ybelow,a,E):
    """Exact inverse fibre for a specified atmospheric E, before hardware.
    Every sheet Y satisfying Y E = rhs has the requested field, provided
    Ya is SPD and the complete passive boundary is well posed.
    If E has a kernel the RHS must vanish on it.
    """
    A,D,a,E=map(S.Matrix,(Ya,Ybelow,a,E))
    if A.shape!=D.shape or a.shape!=E.shape or A.rows!=E.rows:
        raise ValueError('inverse chart')
    rhs=2*A*a-(A+D)*E
    if any(any(S.simplify(t)!=0 for t in rhs*k) for k in E.nullspace()):
        return dict(status='INCONSISTENT_TARGET_FIELD',physical_admission=False)
    return dict(status='LINEAR_SHEET_FIBRE',target=E,required_current=rhs,
                perfect_match_sheet=A-D,physical_admission=False)

def scalar_admission_inverse(Ya,Ylower,rho):
    """Real scalar sheet >=0, lower admittance fixed >=0.
    rho is required admitted fraction of the SAME incident power.
    Exact interval, not a claim that the atmosphere can realize it.
    """
    a,b,r=map(S.Rational,(Ya,Ylower,rho))
    if a<=0 or b<0 or not 0<r<=1:raise ValueError('scalar domain')
    lo=a*(2-r-2*S.sqrt(1-r))/r-b
    hi=a*(2-r+2*S.sqrt(1-r))/r-b
    if hi<0:return dict(status='EMPTY_NONNEGATIVE_SHEET')
    return dict(status='CONDITIONAL_SHEET_INTERVAL',minimum=max(S.S.Zero,lo),maximum=hi,
                match=a-b if a>=b else None)

def site_basis(ns):
    """Existing OCT26 quadrature; weights integrate angular mean, not
    literal cell areas or evidence of a realizable excitation footprint."""
    sites=[];weights=[];ped=[];hall=[]
    for p in product((-1,0,1),repeat=3):
        nn=sum(x!=0 for x in p)
        if not nn:continue
        n=np.array(p)/np.sqrt(nn);w={1:1/21,2:4/105,3:9/280}[nn]
        B=ns['angular'](n);X=np.cross(n,np.eye(3)).T
        sites.append(p);weights.append(w);ped.append(w*B.T@B);hall.append(w*B.T@X@B)
    assert np.linalg.norm(sum(ped)-np.eye(16))<1e-12
    assert np.linalg.norm(sum(hall)-ns['J'])<1e-12
    return sites,np.array(weights),np.array(ped),np.array(hall)

def radial(ns,f):
    """Reuse native shell radial transport. No collector or trace call."""
    if not np.isfinite(f) or f<=0:raise ValueError('frequency')
    A,B,C,D,S0,_,_=ns['shell'](f);yg=ns['yg']
    F=A-B*yg;H=C-D*yg
    # h1=-Ybelow e1 under donor outward h convention.
    Ybelow=-np.linalg.solve(F.T,H.T).T
    if not psd(Ybelow):raise ValueError('lower continuation not passive')
    return F,H,Ybelow,S0

def native_receiver(ns,f,incident,delta_p=None,delta_h=None):
    """Native SI 16-mode planetary receiver with no hardware tap.
    incident columns in sqrt(W), same coherent carrier per column.
    Delta sheet perturbations projected from declared spatial profile.
    """
    F,H,Ybelow,S0=radial(ns,f)
    sites,weights,P,J=site_basis(ns)
    dp=np.zeros(len(sites)) if delta_p is None else np.asarray(delta_p,float)
    dh=np.zeros(len(sites)) if delta_h is None else np.asarray(delta_h,float)
    if dp.shape!=(len(sites),) or dh.shape!=dp.shape or not np.isfinite([*dp,*dh]).all():
        raise ValueError('profile')
    # Donor Pedersen profile 2*(1+.5 axis dot n), normalized by ya.
    base=np.array([2+ns['axis']@ (np.array(p)/np.linalg.norm(p)) for p in sites])
    if np.min(base+dp)<0:raise ValueError('negative local Pedersen')
    sheet=S0+np.einsum('i,ijk->jk',dp,P)+np.einsum('i,ijk->jk',dh,J)
    if not psd(sheet):raise ValueError('sheet not passive')
    a=np.asarray(incident,complex)
    if a.ndim==1:a=a[:,None]
    if a.shape[0]!=16 or not np.isfinite(a).all():raise ValueError('incident modes')
    kap=ns['kappa'];u=a/np.sqrt(kap);I=np.eye(16)
    top=np.linalg.solve(I+sheet+Ybelow,2*u)
    ground=np.linalg.solve(F,top);h1=H@ground;h=-ns['yg']*ground
    def work(a,b):return kap*float(np.vdot(a,b).real)
    inc=work(u,u);ref=work(top-u,top-u);ion=work(top,sheet@top)
    lower=work(top,Ybelow@top);soil=ns['yg']*work(ground,ground)
    radial_loss=work(ground,h)-work(top,h1)
    residual=inc-ref-ion-lower
    if max(abs(residual),abs(lower-soil-radial_loss))>1e-8*max(inc,1e-30):
        raise ValueError('planetary boundary ledger')
    if min(ref,ion,lower,soil,radial_loss)<-1e-9*max(inc,1e-30):
        raise ValueError('negative work')
    return dict(top_field=top,ground_field=ground,lower_admittance=Ybelow,
                sheet=sheet,incident_W=inc,reflected_W=ref,admitted_W=inc-ref,
                ionosphere_heat_W=ion,lower_inward_W=lower,soil_heat_W=soil,
                radial_loss_W=radial_loss,residual_W=residual,
                physical_admission=False)

def reverse_profile(ns,f,incident,target_top,allowed_sites=None):
    """Linear inverse of sheet equation for target top field at fixed
    radial state. Signed real Pedersen/Hall perturbations. Least squares
    witness and residual; NOT positivity-constrained or actuator optimum.
    No antenna/footprint chosen. Reopen feasible candidate in forward.
    """
    F,H,Y,S0=radial(ns,f);sites,w,P,J=site_basis(ns)
    a=np.asarray(incident,complex);E=np.asarray(target_top,complex)
    if a.ndim==1:a=a[:,None]
    if E.ndim==1:E=E[:,None]
    if a.shape!=E.shape or E.shape[0]!=16 or not np.isfinite(a).all() or not np.isfinite(E).all():
        raise ValueError('target chart')
    ids=list(range(len(sites))) if allowed_sites is None else list(allowed_sites)
    if not ids or len(set(ids))!=len(ids) or any(type(j)!=int or not 0<=j<len(sites) for j in ids):
        raise ValueError('support')
    rhs=2*a/np.sqrt(ns['kappa'])-(np.eye(16)+Y+S0)@E
    def realify(x):return np.r_[x.real.ravel(),x.imag.ravel()]
    K=np.column_stack([realify(M@E) for M in list(P[ids])+list(J[ids])])
    # Least weighted profile norm: sum w_i*(dp_i²+dh_i²).
    W=np.sqrt(np.r_[w[ids],w[ids]])
    z,_,rank,svals=np.linalg.lstsq(K/W,realify(rhs),rcond=1e-12);x=z/W
    residual=realify(rhs)-K@x
    dp=np.zeros(len(sites));dh=dp.copy();dp[ids]=x[:len(ids)];dh[ids]=x[len(ids):]
    scale=max(np.linalg.norm(realify(rhs)),np.linalg.norm(E),1e-30)
    status='LINEAR_RESIDUAL' if np.linalg.norm(residual)>1e-9*scale else 'LINEAR_CANDIDATE'
    forward=None
    if status=='LINEAR_CANDIDATE':
        try:forward=native_receiver(ns,f,a,dp,dh)
        except ValueError:status='CANDIDATE_REFUSED_BY_FORWARD_DOMAIN'
        if forward is not None:
            if np.linalg.norm(forward['top_field']-E)>1e-8*max(np.linalg.norm(E),1e-30):
                raise ValueError('inverse replay mismatch')
            status='CONDITIONAL_FORWARD_REPLAY'
    return dict(status=status,delta_p=dp,delta_h=dh,rank=int(rank),
                residual_norm=float(np.linalg.norm(residual)),profile_norm_sq=float(z@z),
                quadrature_support_weight=float(sum(w[ids])),forward=forward,physical_admission=False)

def fixture():
    # Absorption/matching is NOT downstream access. Same total matched
    # admittance, radically different heat/continuation partitions.
    a=exact_receiver([[1]],[[S.Rational(9,10)]],[[S.Rational(1,10)]],[[1]])
    b=exact_receiver([[1]],[[S.Rational(1,10)]],[[S.Rational(9,10)]],[[1]])
    assert a['admitted']==b['admitted']==1 and a['lower_inward']==S.Rational(1,10) and b['lower_inward']==S.Rational(9,10)
    x=scalar_admission_inverse(1,S.Rational(1,2),1);assert x['minimum']==x['maximum']==S.Rational(1,2)
    assert scalar_admission_inverse(1,2,1)['status']=='EMPTY_NONNEGATIVE_SHEET'
    assert required_sheet([[1]],[[0]],[[1,0]],[[0,1]])['status']=='INCONSISTENT_TARGET_FIELD'
    # Known conditional profile inverse, same native radial carrier.
    ns=original();a=np.zeros(16,complex);a[0]=1
    r=native_receiver(ns,.005,a);u=reverse_profile(ns,.005,a,r['top_field'])
    assert u['status']=='CONDITIONAL_FORWARD_REPLAY'
    assert np.linalg.norm(u['delta_p'])+np.linalg.norm(u['delta_h'])<1e-8
    assert abs(r['admitted_W']-r['ionosphere_heat_W']-r['lower_inward_W'])<1e-8
    print('PASS receiver-first admission, inverse sheet, native planetary state and no-hardware controls',flush=True)
if __name__=='__main__':fixture()
