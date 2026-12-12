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

# Observed neutral-frame exchange, and signed multiscale decomposition.
# Retrospective arithmetic on specified field/flow values, not a source
# prediction, a control model, or a proof of available terminal work.
def neutral_frame_work(E,J,u,B):
    """Nonrelativistic neutral-frame E'=E+u cross B. For the declared
    current J, J.E = J.E' + u.(J cross B). The latter is signed work on
    neutral motion in the ionospheric energy-exchange convention.
    J.E' equals frictional heat only with the relevant constitutive
    balance (no unresolved inertia, pressure or other work).
    """
    E,J,u,B=map(S.Matrix,(E,J,u,B))
    if any(v.shape!=(3,1) or any(x.is_Rational is not True for x in v)
           for v in (E,J,u,B)):
        raise ValueError('exact real vector chart')
    em=J.dot(E);relative=J.dot(E+u.cross(B))
    mechanical=u.dot(J.cross(B))
    assert em==relative+mechanical
    return dict(em_transfer=em,neutral_frame_work=relative,
                mechanical_work=mechanical,physical_admission=False)

def multiscale_flux_forms(normal,mu):
    """Real instantaneous carrier (E_large,E_residual,B_large,B_residual),
    each a 3-vector in common physical units. All four signed products
    retained. No orthogonality assumption; filters are not automatically
    orthogonal projections. An exact split on common support is required.
    """
    D=normal_flux_form(normal,mu);K=D[:3,3:]
    forms={}
    for name,i,j in (('large_large',0,6),('large_residual',0,9),
                     ('residual_large',3,6),('residual_residual',3,9)):
        M=S.zeros(12);M[i:i+3,j:j+3]=K;M[j:j+3,i:i+3]=K.T
        forms[name]=M
    L=S.zeros(6,12);I=S.eye(3)
    L[:3,:3]=I;L[:3,3:6]=I;L[3:,6:9]=I;L[3:,9:12]=I
    total=L.T*D*L
    assert total==sum(forms.values(),S.zeros(12))
    # The published E-only split uses the SAME total perturbation B
    # for both E components. It retains cross terms automatically.
    return dict(total=total,terms=forms,
                large_E=forms['large_large']+forms['large_residual'],
                residual_E=forms['residual_large']+forms['residual_residual'])

def multiscale_inward_bounds(normal,mu,observations,duals):
    """Certificate on one co-indexed covariance and actual observation
    support. Bounds are for signed inward mean flux, not integrated
    work, a spatial extrapolation, or a receiver capacity. Missing
    certificate stays unknown. No summing separately sampled extrema.
    """
    f=multiscale_flux_forms(normal,mu)
    forms=dict(total=f['total'],large_E=f['large_E'],
               residual_E=f['residual_E'],**f['terms'])
    if set(duals)-set(forms):raise ValueError('unknown flux objective')
    result={}
    for name,D in forms.items():
        c=duals.get(name,{})
        if set(c)-{'lower','upper'}:raise ValueError('unknown dual side')
        lo=certificate(-D,observations,c['lower'],'lower')['bound'] if 'lower' in c else None
        hi=certificate(-D,observations,c['upper'],'upper')['bound'] if 'upper' in c else None
        if lo is not None and hi is not None and lo>hi:raise ValueError('inconsistent bounds')
        result[name]=(lo,hi)
    return dict(bounds=result,physical_admission=False,useful_work_bound=None)

def partition_geometry_fixture():
    # Neutral wind supplies heat even with zero laboratory EM transfer.
    x=neutral_frame_work([0,0,0],[1,0,0],[0,1,0],[0,0,1])
    assert x['em_transfer']==0 and x['neutral_frame_work']==1 and x['mechanical_work']==-1
    x=neutral_frame_work([2,0,0],[1,0,0],[0,-1,0],[0,0,1])
    assert x['em_transfer']==2 and x['neutral_frame_work']==1 and x['mechanical_work']==1
    # Mixed terms cannot be dropped with arbitrary field splits.
    f=multiscale_flux_forms([0,0,1],1)
    x=S.Matrix([1,0,0, -1,0,0, 0,1,0, 0,1,0]);C=x*x.T
    assert witness(f['total'],[],C)==0
    assert witness(f['large_E'],[],C)==2
    assert witness(f['residual_E'],[],C)==-2
    assert witness(f['terms']['large_residual'],[],C)==1
    M=f['total'];obs=[(M,0,0)]
    z=multiscale_inward_bounds([0,0,1],1,obs,{'total':{'lower':[-1],'upper':[-1]}})
    assert z['bounds']['total']==(0,0)
    assert z['bounds']['large_E']==(None,None)
    print('PASS signed wind exchange, mixed-scale cancellation and missing-moment controls',flush=True)

if __name__=='__main__':partition_geometry_fixture()

# Direct retrospective terminal work on a common observation carrier.
# Unlike products of separately measured open/short readings, the
# off-diagonal second moment is actual signed mean terminal power.
def terminal_power_form(voltage_scale=1,current_scale=1):
    v,i=map(rational,(voltage_scale,current_scale))
    if min(v,i)<=0:raise ValueError('positive SI scale')
    return S.Matrix([[0,v*i/2],[v*i/2,0]])

def terminal_power_bounds(observations,duals,voltage_scale=1,current_scale=1):
    """Real x=(V,I) at ONE actual loaded terminal and common clock.
    Current positive into the selected load. Observations refer to
    the same joint second moment. Different meter modes are NOT
    observations of this carrier. No source attribution inferred.
    """
    D=terminal_power_form(voltage_scale,current_scale)
    if set(duals)-{'lower','upper'}:raise ValueError('unknown dual side')
    lo=certificate(D,observations,duals['lower'],'lower')['bound'] if 'lower' in duals else None
    hi=certificate(D,observations,duals['upper'],'upper')['bound'] if 'upper' in duals else None
    if lo is not None and hi is not None and lo>hi:raise ValueError('contradictory terminal bounds')
    return lo,hi

def resistive_dissipation_bounds(resistance,mean_current=None,mean_square=None):
    """Independent nonnegative R enclosure on the same historical
    resistor and clock; pointwise bounds if R varies. Jensen gives a
    lower on mean I squared from a certified mean signed current.
    No upper from a mean alone. Dissipation is not useful export
    or natural-source attribution. R inferred from distinct open/short
    measurements is NOT an independent same-load resistance receipt.
    """
    def pair(p):
        if p is None:return None,None
        a,b=(None if x is None else rational(x) for x in p)
        if a is not None and b is not None and a>b:raise ValueError('inverted interval')
        return a,b
    r,R=pair(resistance);a,b=pair(mean_current);l,u=pair(mean_square)
    if any(x is not None and x<0 for x in (r,R,l,u)):raise ValueError('negative dissipation data')
    r=0 if r is None else r
    lower=max(0 if l is None else l,a*a if a is not None and a>0 else 0,
              b*b if b is not None and b<0 else 0)
    if u is not None and u<lower:raise ValueError('inconsistent current moments')
    hi=0 if R==0 or u==0 else None if R is None or u is None else R*u
    return dict(mean_dissipation_W=(r*lower,hi),physical_admission=False)

def terminal_observation_fixture():
    D=terminal_power_form();C=S.Matrix([[4,2],[2,1]])
    assert witness(D,[],C)==2
    obs=[(D,1,2)]
    assert terminal_power_bounds(obs,{'lower':[1],'upper':[1]})==(1,2)
    # Same marginal second moments can give opposite signed work.
    a=S.diag(1,0);b=S.diag(0,1)
    obs=[(a,4,4),(b,1,1)]
    assert witness(D,obs,C)==2
    assert witness(D,obs,S.Matrix([[4,-2],[-2,1]]))==-2
    assert terminal_power_bounds(obs,{})==(None,None)
    assert terminal_power_bounds(obs,{'lower':[-S.Rational(1,4),-1],
                                       'upper':[S.Rational(1,4),1]})==(-2,2)
    assert resistive_dissipation_bounds([2,3],[-2,-1])['mean_dissipation_W']==(2,None)
    assert resistive_dissipation_bounds([2,3],[-1,1],[2,4])['mean_dissipation_W']==(4,12)
    print('PASS signed terminal moments, missing cross moment and current-only dissipation controls',flush=True)

if __name__=='__main__':terminal_observation_fixture()

# Retrospective source separation on one declared terminal carrier.
# No inference of individual source efforts from total current, and
# no counterfactual current or circuit synthesis.
def attributed_terminal_forms():
    """Real x=(V_selected,V_other,I) with a separately justified
    additive voltage partition at the SAME measured terminal.
    Each source effort pairs with the actual common current, not
    a separately estimated current for that source. If the assumed
    voltage partition is not physically justified this is only algebra.
    """
    D=terminal_power_form()
    a=S.zeros(3);b=S.zeros(3)
    a[0,2]=a[2,0]=D[0,1]
    b[1,2]=b[2,1]=D[0,1]
    L=S.Matrix([[1,1,0],[0,0,1]])
    total=L.T*D*L
    assert total==a+b
    return dict(total=total,selected=a,other=b)

def attributed_terminal_bounds(observations,duals,*,partition_admitted=False):
    """Reuse signed covariance certificates only on an independently
    admitted source partition. Successful arithmetic cannot establish
    that the declared effort split corresponds to actual natural and
    nonnatural sources. Missing duals leave signed endpoints unknown.
    """
    if type(partition_admitted) is not bool:
        raise ValueError('explicit partition premise')
    forms=attributed_terminal_forms()
    if set(duals)-set(forms):raise ValueError('unknown terminal objective')
    bounds={}
    for k,D in forms.items():
        c=duals.get(k,{})
        if set(c)-{'lower','upper'}:raise ValueError('unknown dual side')
        lo=certificate(D,observations,c['lower'],'lower')['bound'] if 'lower' in c else None
        hi=certificate(D,observations,c['upper'],'upper')['bound'] if 'upper' in c else None
        if lo is not None and hi is not None and lo>hi:raise ValueError('inconsistent interval')
        bounds[k]=(lo,hi) if k=='total' or partition_admitted else (None,None)
    return dict(bounds=bounds,partition_premise=partition_admitted,
                physical_admission=False,net_useful_work=None)

def source_attribution_fixture():
    f=attributed_terminal_forms()
    # Identical actual total V=1 and I=1. Two different effort
    # partitions, including an opposing source. No unique attribution.
    a=S.Matrix([1,0,1]);b=S.Matrix([-1,2,1])
    L=S.Matrix([[1,1,0],[0,0,1]])
    assert L*a==L*b
    obs=[(f['total'],1,1)]
    assert witness(f['selected'],obs,a*a.T)==1
    assert witness(f['selected'],obs,b*b.T)==-1
    assert identify(f['selected'],obs)['status']=='NOT_IDENTIFIED_GLOBALLY'
    z=attributed_terminal_bounds(obs,{'total':{'lower':[1],'upper':[1]}})
    assert z['bounds']['total']==(1,1) and z['bounds']['selected']==(None,None)
    # Separately paid selected contribution and total identify other.
    obs.append((f['selected'],-1,-1))
    ds={'total':{'lower':[1,0],'upper':[1,0]},
        'selected':{'lower':[0,1],'upper':[0,1]},
        'other':{'lower':[1,-1],'upper':[1,-1]}}
    z=attributed_terminal_bounds(obs,ds,partition_admitted=True)
    assert z['bounds']==dict(total=(1,1),selected=(-1,-1),other=(2,2))
    assert attributed_terminal_bounds(obs,ds)['bounds']['selected']==(None,None)
    print('PASS signed source effort partition, identical terminal observation and unpaid attribution controls',flush=True)

if __name__=='__main__':source_attribution_fixture()
