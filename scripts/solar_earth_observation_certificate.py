"""Exact certificates for partially observed common-source covariance.
No inferred geographic source, hardware or atmospheric control design.
Observations are supplied Hermitian linear work forms with certified
bounds on one fixed source chart. No solver or statistical confidence
claim: verify a dual certificate and explicit PSD witness if supplied.
"""
import sympy as S
from solar_earth_common_source_comparison import clean,psd,covariance_work
from solar_earth_upstream_receiver_weld import zero

def rational(x):
    if isinstance(x,float) or S.sympify(x).has(S.Float):
        raise ValueError('exact coefficient required')
    return S.Rational(x)

def matrix(A,n):
    A=S.Matrix(A)
    if A.shape!=(n,n) or A!=A.H or A.has(S.Float):
        raise ValueError('exact Hermitian chart')
    return A

def chart(D,observations):
    D=S.Matrix(D);n=D.rows
    if n<1:raise ValueError('empty chart')
    D=matrix(D,n);rows=[]
    for M,l,u in observations:
        M=matrix(M,n);l,u=map(rational,(l,u))
        if l>u:raise ValueError('observation interval')
        rows.append((M,l,u))
    return D,rows

def certificate(D,observations,coefficients,side):
    """For upper bound require sum c_j M_j - D PSD; for lower
    require opposite residual PSD. Signed coefficients choose the
    appropriate observation interval endpoint. Trace budgets can be
    supplied as identity observations; not assumed from local readings."""
    D,rows=chart(D,observations);c=list(map(rational,coefficients))
    if len(c)!=len(rows) or side not in ('lower','upper'):raise ValueError('dual chart')
    A=clean(sum((v*r[0] for v,r in zip(c,rows)),S.zeros(D.rows)))
    residual=clean(A-D if side=='upper' else D-A)
    if not psd(residual):raise ValueError('dual Loewner certificate not admitted')
    bound=sum((v*(u if (v>=0)==(side=='upper') else l) for v,(_,l,u) in zip(c,rows)),S.S.Zero)
    return dict(side=side,bound=bound,residual=residual,physical_admission=False)

def witness(D,observations,C):
    D,rows=chart(D,observations);C=matrix(C,D.rows)
    if not psd(C):raise ValueError('source witness PSD')
    v=[covariance_work(M,C) for M,_,_ in rows]
    if any(not l<=x<=u for x,(_,l,u) in zip(v,rows)):raise ValueError('source outside observations')
    return covariance_work(D,C)

def identify(D,observations):
    """Exact linear descent through arbitrary Hermitian observations,
    including total trace. Sufficiency for all PSD C. If the linear span
    fails, construct two PSD witnesses with identical exact observations
    using a signed Hermitian null residual around a strictly positive
    abstract covariance. These witnesses need NOT inhabit any specific
    measured observation interval or a rank-restricted boundary face."""
    D,rows=chart(D,observations);n=D.rows
    def realvec(A):
        v=S.Matrix(list(A));return v.applyfunc(S.re).col_join(v.applyfunc(S.im))
    K=S.Matrix.hstack(*(realvec(M) for M,_,_ in rows)) if rows else S.zeros(2*n*n,0)
    b=realvec(D);p=clean(K*K.pinv()*b)
    residual=b-p
    if zero(residual):
        w=clean(K.pinv()*b)
        if any(v.is_Rational is not True for v in w):raise ValueError('nonrational descent')
        return dict(status='IDENTIFIED_LINEAR_SPAN',coefficients=w)
    # Orthogonal residual in the Hermitian real-linear space.
    R=clean(S.Matrix(n,n,list(residual[:n*n])+[]) + S.I*S.Matrix(n,n,list(residual[n*n:])))
    assert R==R.H and all(zero(S.trace(M*R)) for M,_,_ in rows)
    assert S.trace(D*R).is_positive is True
    # Gershgorin bound using sum of absolute real and imaginary parts.
    t=1+sum(abs(S.re(v))+abs(S.im(v)) for v in R)
    C0=t*S.eye(n);C1=clean(C0+R)
    assert psd(C0) and psd(C1)
    return dict(status='NOT_IDENTIFIED_GLOBALLY',residual=R,witnesses=[C0,C1],
                objective_difference=S.simplify(S.trace(D*R)))

def fixture():
    R=S.Rational;I=S.eye(3);M=S.diag(1,0,0);D=S.diag(0,1,-1)
    obs=[(I,2,2),(M,1,1)]
    lo=certificate(D,obs,[-1,1],'lower');hi=certificate(D,obs,[1,-1],'upper')
    assert lo['bound']==-1 and hi['bound']==1
    assert witness(D,obs,S.diag(1,1,0))==1
    assert witness(D,obs,S.diag(1,0,1))==-1
    assert identify(D,obs)['status']=='NOT_IDENTIFIED_GLOBALLY'
    assert identify(I-M,obs)['status']=='IDENTIFIED_LINEAR_SPAN'
    # Independent uncertainty: negative coefficient reverses endpoint.
    obs2=[(I,2,3),(M,R(1,2),1)]
    assert certificate(D,obs2,[1,-1],'upper')['bound']==R(5,2)
    print('PASS signed partial covariance certificate, trace and hidden residual controls',flush=True)
if __name__=='__main__':fixture()

# Direct signed energy objective on a co-indexed field carrier. Reuse the
# existing observation dual; no inference of modal power from amplitudes.
def normal_flux_form(normal, mu, e_scale=1, b_scale=1):
    """Real instantaneous x=(Ex,Ey,Ez,Bx,By,Bz), in declared scaled
    coordinates. Physical E=e_scale*x[:3], B=b_scale*x[3:].
    n is outward unit normal. Returns x^T D x=(E cross B).n/mu.
    For a perturbation carrier this is ONLY the perturbation product.
    For an RMS complex spectral carrier take Re(E cross conj(B)).n/mu
    with the appropriate RMS convention; not peak-amplitude phasors.
    """
    n=S.Matrix(normal)
    if n.shape!=(3,1) or any(v.is_real is not True or v.has(S.Float) for v in n) or S.simplify(n.dot(n)-1)!=0:
        raise ValueError('exact unit normal required')
    mu,e_scale,b_scale=map(rational,(mu,e_scale,b_scale))
    if min(mu,e_scale,b_scale)<=0:raise ValueError('positive SI scale required')
    K=S.Matrix([[0,n[2],-n[1]],[-n[2],0,n[0]],[n[1],-n[0],0]])*e_scale*b_scale/mu
    D=S.zeros(3).row_join(K/2).col_join((K.T/2).row_join(S.zeros(3)))
    assert D==D.T
    return D

def flux_observation_bounds(normal,mu,observations,lower_coeffs=None,upper_coeffs=None,
                            e_scale=1,b_scale=1):
    """Bound inward mean signed flux directly using certified joint
    field second moments, not reconstruction of all field coordinates.
    Coefficients have the units dictated by the observation chart.
    Unknown certificate remains unknown, never silently zero.
    """
    D=-normal_flux_form(normal,mu,e_scale,b_scale)
    lo=None if lower_coeffs is None else certificate(D,observations,lower_coeffs,'lower')['bound']
    hi=None if upper_coeffs is None else certificate(D,observations,upper_coeffs,'upper')['bound']
    if lo is not None and hi is not None and lo>hi:raise ValueError('inconsistent flux certificates')
    return dict(inward_lower=lo,inward_upper=hi,physical_admission=False)

def unresolved_scale_flux(normal,mu,e2_upper,b2_upper,scale_ratio=1):
    """Exact Young/Loewner residual certificate. Inputs bound omitted
    mean squared norms in common SI E,B units. Fixed normal, common
    weighted orthogonal projection and same time/area measure required
    to add this to the coarse signed product; arbitrary smoothing or
    satellite sampling does NOT imply these premises.
    For any positive scale_ratio, |mean residual E cross B / mu|
    <= (scale_ratio*E2 + B2/scale_ratio)/(2*mu).
    """
    mu,rho=map(rational,(mu,scale_ratio))
    if min(mu,rho)<=0:raise ValueError('positive residual scales')
    E,B=map(rational,(e2_upper,b2_upper))
    if min(E,B)<0:raise ValueError('nonnegative residual moments')
    M=S.diag(1,1,1,0,0,0);N=S.eye(6)-M
    c=[rho/(2*mu),1/(2*mu*rho)]
    return flux_observation_bounds(normal,mu,[(M,0,E),(N,0,B)],[-v for v in c],c)

def signed_flux_fixture():
    n=[0,0,1];D=normal_flux_form(n,1)
    x=S.Matrix([2,3,0,5,7,0])
    assert (x.T*D*x)[0]==-1
    assert normal_flux_form([0,0,-1],1)==-D
    # A signed flux observation pays the objective without all 21
    # independent real symmetric second-moment coordinates.
    assert flux_observation_bounds(n,1,[(D,-3,-2)],[-1],[-1])['inward_lower']==2
    assert flux_observation_bounds(n,1,[(D,-3,-2)],[-1],[-1])['inward_upper']==3
    # Identical marginal norms, opposite flux or zero flux.
    M=S.diag(1,1,1,0,0,0);N=S.eye(6)-M
    obs=[(M,1,1),(N,1,1)]
    a=S.Matrix([1,0,0,0,1,0]);b=S.Matrix([1,0,0,0,-1,0])
    assert witness(D,obs,a*a.T)==1 and witness(D,obs,b*b.T)==-1
    z=unresolved_scale_flux(n,1,1,1)
    assert z['inward_lower']==-1 and z['inward_upper']==1
    assert unresolved_scale_flux(n,1,4,1,S.Rational(1,2))['inward_upper']==2
    assert flux_observation_bounds(n,1,obs)['inward_upper'] is None
    # Exact weighted coarse/fine split, sign not monotonically improved.
    for y in (a,b):
        coarse=(a+y)/2
        residuals=[a-coarse,y-coarse]
        full=(a.T*D*a+y.T*D*y)[0]/2
        assert full==(coarse.T*D*coarse)[0]+sum((v.T*D*v)[0] for v in residuals)/2
    print('PASS signed flux objective, missing phase, scale residual and direct observation controls',flush=True)
if __name__=='__main__':signed_flux_fixture()
