"""Planetary receiver first: finite upstream field-line network and loaded
magnetosphere/ionosphere wave feedback, exact rational complex algebra.

Reduced passive shear-Alfven transmission-line chart, NOT a global MHD
solution or solar-wind measurement. No exciter or collector selected.
Port waves normalized to sqrt(power); all columns share a mode chart.
"""
import sympy as S
import numpy as np
from solar_earth_planetary_receiver import exact_receiver,native_receiver,reverse_profile
from solar_earth_coarse_finite_access import original,herm

def h(A):return (A+A.H)/2
def zero(A):return all(S.simplify(x)==0 for x in A) if isinstance(A,S.MatrixBase) else S.simplify(A)==0
def work(A):return S.simplify(S.trace(A.H*A))
def passive(A):
    return A.is_positive_semidefinite is True

def fieldline_network(D,Z,Y,B):
    """Finite field-line graph, branch series impedance Z, nodal shunt Y,
    B maps power-normalized waves to nodal currents. Reference admittance
    at ports is encoded by B B^H; b=B^H e-a. For 1D uniform shear-Alfven
    chart choose series R'+i*w*L', shunt G'+i*w*C' times segment length,
    with L'C'=1/v_A², L'/C'=Z_A² in the chosen physical effort chart.
    Metric/area and flux-tube geometry must derive L',C' externally.
    """
    D,Z,Y,B=map(S.Matrix,(D,Z,Y,B))
    n,k=D.shape
    if Z.shape!=(k,k) or Y.shape!=(n,n) or B.rows!=n or not passive(h(Z)) or not passive(h(Y)):
        raise ValueError('fieldline chart/passivity')
    if Z.det().is_zero is not False:raise ValueError('series singular')
    N=D*Z.inv()*D.H+Y+B*B.H
    if N.det().is_zero is not False:raise ValueError('unanchored network')
    E=N.inv()*2*B;J=Z.inv()*D.H*E
    T=B.H*E-S.eye(B.cols)
    loss=J.H*h(Z)*J+E.H*h(Y)*E
    assert zero(S.eye(B.cols)-T.H*T-loss)
    if not passive(loss.applyfunc(S.simplify)):raise ValueError('unverified network loss')
    return dict(scattering=T.applyfunc(S.simplify),nodal_field=E,branch_current=J,
                loss=loss.applyfunc(S.simplify),physical_admission=False)

def split(T,m):
    T=S.Matrix(T)
    if not 0<m<T.rows or T.rows!=T.cols or not passive((S.eye(T.rows)-T.H*T).applyfunc(S.simplify)):
        raise ValueError('nonpassive upstream scattering')
    return T[:m,:m],T[:m,m:],T[m:,:m],T[m:,m:]

def upstream_exact(T,m,YI,YB,u):
    """Outer forcing u fixed, internal incidence a solved jointly with
    atmospheric reflection b. Same exterior forcing does NOT imply same a.
    YI/YB are normalized to unit wave admittance at internal port."""
    T=S.Matrix(T);U,V,W,R=split(T,m);YI,YB,u=map(S.Matrix,(YI,YB,u));n=R.rows;I=S.eye(n)
    if YI.shape!=(n,n) or YB.shape!=(n,n) or u.rows!=m or not passive(h(YI)) or not passive(h(YB)):
        raise ValueError('receiver chart')
    P=2*(I+YI+YB).inv();Gamma=P-I
    F=I-R*Gamma
    if F.det().is_zero is not False:raise ValueError('unresolved internal resonance')
    a=F.inv()*W*u;b=Gamma*a;out=U*u+V*b
    rec=exact_receiver(I,YI,YB,a)
    assert zero(rec['reflection']-b)
    inp=S.Matrix.vstack(u,b)
    transport=S.simplify(S.trace(inp.H*(S.eye(T.rows)-T.H*T)*inp))
    assert zero(work(u)-work(out)-transport-rec['sheet_heat']-rec['lower_inward'])
    return dict(rec,internal_incident=a,external_out=out,external_input=work(u),
                external_reflected=work(out),upstream_loss=transport,
                external_admitted=work(u)-work(out),physical_admission=False)

def target_sheet_fibre(T,m,YB,u,E):
    """Target planetary field -> required ionospheric current including
    upstream feedback. Keep complete affine sheet fibre, not one optimum.
    Singular I+R is a retained unresolved chart rather than impossibility."""
    U,V,W,R=split(T,m);u,E,YB=map(S.Matrix,(u,E,YB));I=S.eye(R.rows)
    if E.rows!=R.rows or u.rows!=m or E.cols!=u.cols or YB.shape!=R.shape:
        raise ValueError('target chart')
    F=I+R
    if F.det().is_zero is not False:return dict(status='SINGULAR_FEEDBACK_CHART')
    a=F.inv()*(W*u+R*E);rhs=2*a-(I+YB)*E
    if any(not zero(rhs*k) for k in E.nullspace()):
        return dict(status='INCONSISTENT_FIELD')
    # Particular matrix plus arbitrary left action annihilating E.
    Y0=rhs*E.pinv();N=I-E*E.pinv()
    assert zero(Y0*E-rhs) and zero(N*E)
    return dict(status='AFFINE_SHEET_FIBRE',particular=Y0,null_projector=N,
                internal_incident=a,required_current=rhs,physical_admission=False)

def native_closed(ns,f,T,u,dp=None,dh=None):
    """Weld upstream scattering to actual native shell at supplied spectrum.
    All wave coordinates in sqrt(W); no collector or trace invoked."""
    T=np.asarray(T,complex);u=np.asarray(u,complex)
    if u.ndim==1:u=u[:,None]
    m=u.shape[0];n=16
    if T.shape!=(m+n,m+n) or not np.isfinite(T).all() or not np.isfinite(u).all():
        raise ValueError('wave chart')
    loss=herm(np.eye(m+n)-T.conj().T@T)
    if np.linalg.eigvalsh(loss)[0]<-1e-10:raise ValueError('upstream not passive')
    U,V,W,R=T[:m,:m],T[:m,m:],T[m:,:m],T[m:,m:]
    base=native_receiver(ns,f,np.eye(n),dp,dh)
    kap=ns['kappa'];Gamma=np.sqrt(kap)*base['top_field']-np.eye(n)
    F=np.eye(n)-R@Gamma
    if np.linalg.cond(F)>1e12:raise ValueError('unresolved feedback conditioning')
    a=np.linalg.solve(F,W@u);b=Gamma@a;out=U@u+V@b
    r=native_receiver(ns,f,a,dp,dh)
    X=np.vstack((u,b));d=float(np.vdot(X,loss@X).real)
    inp=float(np.vdot(u,u).real);ex=float(np.vdot(out,out).real)
    defect=inp-ex-d-r['ionosphere_heat_W']-r['lower_inward_W']
    if abs(defect)>1e-8*max(inp,1e-30) or np.linalg.norm(np.sqrt(kap)*r['top_field']-a-b)>1e-8*max(np.linalg.norm(a),1e-30):
        raise ValueError('whole feedback ledger')
    return dict(r,external_incident_W=inp,external_out_W=ex,upstream_loss_W=d,
                external_admitted_W=inp-ex,internal_incident=a,
                whole_residual_W=defect,physical_admission=False)

def native_target(ns,f,T,u,target_top,allowed_sites=None):
    """Derive atmospheric conductance-profile inverse from target planetary
    field on same upstream forcing; replay full closed feedback candidate."""
    T=np.asarray(T,complex);u=np.asarray(u,complex);E=np.asarray(target_top,complex)
    if u.ndim==1:u=u[:,None]
    if E.ndim==1:E=E[:,None]
    m=u.shape[0]
    if T.shape!=(m+16,m+16) or E.shape!=(16,u.shape[1]):
        raise ValueError('target wave chart')
    R,W=T[m:,m:],T[m:,:m]
    F=np.eye(16)+R
    if np.linalg.cond(F)>1e12:return dict(status='SINGULAR_FEEDBACK_CHART')
    a=np.linalg.solve(F,W@u+R@(np.sqrt(ns['kappa'])*E))
    z=reverse_profile(ns,f,a,E,allowed_sites)
    if z['status']=='CONDITIONAL_FORWARD_REPLAY':
        try:r=native_closed(ns,f,T,u,z['delta_p'],z['delta_h'])
        except ValueError:return dict(z,status='FULL_FEEDBACK_REPLAY_REFUSED')
        if np.linalg.norm(r['top_field']-E)>1e-8*max(np.linalg.norm(E),1e-30):
            raise ValueError('whole target replay mismatch')
        z.update(status='CONDITIONAL_WHOLE_FEEDBACK_REPLAY',whole=r)
    return z

def fixture():
    # One resistive field-line segment with two wave-reference ports.
    r=fieldline_network([[-1],[1]],[[1]],S.zeros(2),S.eye(2))
    T=r['scattering'];assert T==S.Matrix([[S.Rational(1,3),S.Rational(2,3)],[S.Rational(2,3),S.Rational(1,3)]])
    a=upstream_exact(T,1,[[S.Rational(3,4)]],[[S.Rational(1,4)]],[[1]])
    b=upstream_exact(T,1,[[S.Rational(1,4)]],[[S.Rational(1,4)]],[[1]])
    assert a['internal_incident']!=b['internal_incident']
    assert a['external_admitted']!=b['external_admitted']
    assert upstream_exact(T,1,[[1]],[[1]],[[0]])['external_admitted']==0
    y=target_sheet_fibre(T,1,[[S.Rational(1,4)]],[[1]],b['field'])
    assert y['particular']==S.Matrix([[S.Rational(1,4)]])
    assert y['null_projector']==S.zeros(1)
    # Two independent incident columns requiring incompatible field.
    assert target_sheet_fibre(T,1,[[1]],[[1,0]],[[0,1]])['status']=='INCONSISTENT_FIELD'
    # Native 16-mode conditional upstream two-port (same segment per mode).
    ns=original();A=np.eye(16)/3;B=2*np.eye(16)/3;Tn=np.block([[A,B],[B,A]])
    u=np.zeros(16,complex);u[0]=1
    f=.005 # fixture only, not selected operating frequency
    x=native_closed(ns,f,Tn,u);y=native_target(ns,f,Tn,u,x['top_field'])
    assert y['status']=='CONDITIONAL_WHOLE_FEEDBACK_REPLAY'
    print('PASS whole upstream field-line and planetary feedback inverse controls',flush=True)
if __name__=='__main__':fixture()
