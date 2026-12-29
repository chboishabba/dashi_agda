"""Common-source comparison on an abstract passive finite network.

Exact rational/complex algebra, not a physical atmosphere, source fit,
actuator, collector geometry or operational design. Source amplitudes
are indexed columns in one common exterior wave chart. All load caps
are pointwise relaxations; no causal broadband synthesis asserted.
"""
import sympy as S
from solar_earth_upstream_receiver_weld import split, upstream_exact, h, zero

def clean(A):
    return A.applyfunc(S.simplify)

def psd(A):
    A=clean(A)
    return A==A.H and A.is_positive_semidefinite is True

def exact_port(T,m,YI,YB,B):
    """Eliminate upstream feedback on the same exterior source chart.
    B is a declared abstract effort/current port map. It is not inferred
    from the natural receiving field, nor a physical collection aperture.
    Refuse semidefinite/singular charts rather than regularizing them."""
    T,YI,YB,B=map(S.Matrix,(T,YI,YB,B))
    U,V,W,R=split(T,m);n=R.rows;I=S.eye(n)
    if YI.shape!=(n,n) or YB.shape!=(n,n) or B.rows!=n or not B.cols or B.rank()!=B.cols or not psd(h(YI)) or not psd(h(YB)):
        raise ValueError('passive port chart')
    F=I+R
    if F.det().is_zero is not False:raise ValueError('singular feedback')
    A=clean((I-R)*F.inv()+YI+YB)
    if h(A).is_positive_definite is not True:raise ValueError('strict energy metric required')
    D=clean(2*F.inv()*W)
    X=clean(A.inv()*D);Z=clean(B.H*A.inv()*B);V0=clean(B.H*X)
    H=clean(h(Z))
    if H.is_positive_definite is not True:raise ValueError('strict port metric required')
    J=clean(H.inv()*V0/2)
    cap=clean(V0.H*H.inv()*V0/4)
    if not psd(cap) or not psd(S.eye(m)-cap):raise ValueError('exterior source ceiling')
    return dict(A=A,D=D,B=B,Z=Z,V=V0,H=H,J=J,cap=cap,
                T=T,m=m,YI=YI,YB=YB,physical_admission=False)

def replay(port,L):
    """One declared passive termination, all source columns; include
    reflection, transport, sheet, lower loss and terminal load.
    Uses the original upstream_exact replay with the identical T."""
    L=S.Matrix(L);Z,V,B=port['Z'],port['V'],port['B'];m=port['m']
    if L.shape!=Z.shape or h(L).is_positive_definite is not True:raise ValueError('strict load chart')
    i=clean((Z+L).inv()*V);E=clean(port['A'].inv()*(port['D']-B*i))
    load=clean(i.H*h(L)*i)
    gap=clean((i-port['J']).H*port['H']*(i-port['J']))
    assert zero(port['cap']-load-gap)
    assert psd(load) and psd(gap)
    YL=clean(B*L.inv()*B.H)
    whole=upstream_exact(port['T'],m,port['YI'],port['YB']+YL,S.eye(m))
    assert zero(E-whole['field'])
    assert zero(B.H*E-L*i)
    # Column-resolved work forms on the same exterior covariance.
    U,Vb,W,R=split(port['T'],m)
    a=whole['internal_incident'];b=whole['reflection'];out=U+Vb*b
    inp=S.Matrix.vstack(S.eye(m),b)
    loss=clean(inp.H*(S.eye(port['T'].rows)-port['T'].H*port['T'])*inp)
    ref=clean(out.H*out);sheet=clean(E.H*h(port['YI'])*E);below=clean(E.H*h(port['YB'])*E)
    assert zero(S.eye(m)-ref-loss-sheet-below-load)
    assert all(psd(q) for q in (ref,loss,sheet,below))
    return dict(load=load,matching_gap=gap,field=E,current=i,
                reflected=ref,upstream_loss=loss,sheet_loss=sheet,lower_loss=below,
                physical_admission=False)

def covariance_work(H,C):
    H,C=map(S.Matrix,(H,C))
    if H.shape!=C.shape or H!=H.H or not psd(C):raise ValueError('covariance chart')
    return S.simplify(S.trace(H*C))

def finite_comparison(active,passive,cov,cost):
    """Entries are (realizable candidate form, valid outer form).
    All entries MUST share source identity, boundary, resource and clock.
    Passive entries include any freely available material history in the
    declared comparison class. Finite set only, not global physical
    passive exhaustion. Costs are independent nonnegative bounds."""
    C=S.Matrix(cov);lo,hi=map(S.Rational,cost)
    if not active or not passive or not 0<=lo<=hi:raise ValueError('comparison chart')
    def interval(row):
        a,b=map(S.Matrix,row)
        if not psd(a) or not psd(b-a):raise ValueError('invalid form interval')
        return covariance_work(a,C),covariance_work(b,C)
    aa=[interval(x) for x in active];pp=[interval(x) for x in passive]
    al,au=max(x[0] for x in aa),max(x[1] for x in aa)
    pl,pu=max(x[0] for x in pp),max(x[1] for x in pp)
    l,u=S.simplify(al-pu-hi),S.simplify(au-pl-lo)
    return dict(lower=l,upper=u,active_bounds=(al,au),passive_bounds=(pl,pu),
                status='POSITIVE_CONDITIONAL' if l>0 else 'NONPOSITIVE_CONDITIONAL' if u<=0 else 'UNRESOLVED',
                full_history_return_required=True,physical_admission=False)

def observed_objective(D,M):
    """Exact objective identifiability for arbitrary complex PSD source
    covariance observed only as M C M^H. No extra trace/priors assumed.
    D=P D P iff objective descends to the observation fibre.
    If not, return signed hidden residual and refuse identification."""
    D,M=map(S.Matrix,(D,M))
    if D.rows!=D.cols or D!=D.H or M.cols!=D.rows:raise ValueError('observation chart')
    P=clean(M.pinv()*M);res=clean(D-P*D*P)
    if not zero(res):
        return dict(status='OBJECTIVE_NOT_IDENTIFIED',residual=res,hidden=S.eye(D.rows)-P)
    Q=clean(M.pinv().H*D*M.pinv())
    assert zero(D-M.H*Q*M)
    return dict(status='IDENTIFIED_ON_OBSERVATION_FIBRE',observation_form=Q,residual=res)

def trace_budget_bound(D,lower,upper):
    """Check a signed Loewner envelope, valid for every PSD covariance
    with trace t: lower*t <= tr(D C) <= upper*t. Not a source estimate."""
    D=S.Matrix(D);l,u=map(S.Rational,(lower,upper))
    if l>u or D!=D.H or not psd(D-l*S.eye(D.rows)) or not psd(u*S.eye(D.rows)-D):
        raise ValueError('uncertified spectral enclosure')
    return l,u

def observed_affine_port(effort,current,common_source=False):
    """Retrospective identifiability audit on a declared abstract affine
    port law e_j=v-Z*i_j. No experiment generation, source fit, load
    selection or extrapolation to an atmospheric receiver.
    common_source is an independently required premise, not inferred
    from clock overlap, similar fields, or a common archive name.
    """
    E,I=map(S.Matrix,(effort,current))
    if E.shape!=I.shape or min(E.shape)<1:
        raise ValueError('observation shape')
    for a in list(E)+list(I):
        if not (S.re(a).is_Rational and S.im(a).is_Rational):
            raise ValueError('exact rational complex observations required')
    n,m=E.shape
    if common_source is not True:
        return dict(status='SOURCE_DRIFT_UNIDENTIFIED',physical_admission=False)
    # Remove the unknown common intercept. Reuse the affine observation
    # fibre pattern of upstream_receiver_weld.target_sheet_fibre.
    D=I[:,1:]-I[:,0]*S.ones(1,m-1)
    Q=E[:,0]*S.ones(1,m-1)-E[:,1:]
    if any(not zero(Q*k) for k in D.nullspace()):
        return dict(status='INCONSISTENT_COMMON_SOURCE_CHART',physical_admission=False)
    P=clean(D*D.pinv()) if m>1 else S.zeros(n)
    Z0=clean(Q*D.pinv()) if m>1 else S.zeros(n)
    N=clean(S.eye(n)-P)
    assert zero(Z0*D-Q) and zero(N*D)
    assert zero(N*N-N) and N==N.H and psd(N)
    # All algebraic candidates are Z0+A*N. Passivity/causality are
    # additional premises, not supplied by this fit.
    return dict(status='FULL_LINEAR_IDENTIFICATION' if D.rank()==n else 'PARTIAL_LINEAR_IDENTIFICATION',
                particular=Z0,observed_projector=P,hidden_projector=N,
                rank=D.rank(),port_dimension=n,
                unconstrained_complex_null_dimension=n*(n-D.rank()),
                passive_candidate_required=True,physical_admission=False)

def check_affine_port_witness(effort,current,Z):
    """Check one supplied passive affine candidate, never synthesize a
    physical source or termination. Strict positivity of the Hermitian
    part is only pointwise passivity in this declared abstract chart."""
    E,I,Z=map(S.Matrix,(effort,current,Z))
    a=observed_affine_port(E,I,True)
    if a['status']=='INCONSISTENT_COMMON_SOURCE_CHART':raise ValueError('inconsistent data')
    if Z.shape!=(E.rows,E.rows) or Z.has(S.Float) or h(Z).is_positive_definite is not True:
        raise ValueError('strict passive candidate required')
    V=clean(E+Z*I)
    if not zero(V-V[:,0]*S.ones(1,V.cols)):
        raise ValueError('common intercept residual')
    return dict(intercept=V[:,0],hidden_projector=a['hidden_projector'],
                physical_admission=False)

def fixture():
    # Abstract observed voltage/current histories: a full hidden passive
    # family can remain even with a common intercept.
    Ie=S.Matrix([[0,1],[0,0]]);Ee=S.Matrix([[2,1],[2,2]])
    obs=observed_affine_port(Ee,Ie,True)
    assert obs['rank']==1 and obs['hidden_projector']==S.diag(0,1)
    assert obs['status']=='PARTIAL_LINEAR_IDENTIFICATION'
    assert observed_affine_port(Ee,Ie)['status']=='SOURCE_DRIFT_UNIDENTIFIED'
    z1=S.diag(1,2);z2=S.diag(1,3)
    assert check_affine_port_witness(Ee,Ie,z1)['intercept']==check_affine_port_witness(Ee,Ie,z2)['intercept']
    I2=S.Matrix([[0,1,0],[0,0,1]])
    E2=S.Matrix([[2,1,2],[2,2,0]])
    assert observed_affine_port(E2,I2,True)['particular']==z1
    assert observed_affine_port(E2,I2,True)['status']=='FULL_LINEAR_IDENTIFICATION'
    assert observed_affine_port(S.Matrix([[1,2]]),S.Matrix([[0,0]]),True)['status']=='INCONSISTENT_COMMON_SOURCE_CHART'
    # Purely dimensionless reciprocal two-mode network. No Earth parameter.
    R=S.Rational;I=S.eye(2);T=(I/3).row_join(2*I/3).col_join((2*I/3).row_join(I/3))
    YB=I/4;B=I
    p=exact_port(T,2,S.diag(R(3,4),R(1,4)),YB,B)
    a=exact_port(T,2,S.diag(R(1,4),R(3,4)),YB,B)
    P=replay(p,p['Z'].H);A=replay(a,a['Z'].H)
    assert P['load']==S.diag(R(1,6),R(1,4))
    assert A['load']==S.diag(R(1,4),R(1,6))
    D=A['load']-P['load'];assert D==S.diag(R(1,12),-R(1,12))
    assert trace_budget_bound(D,-R(1,12),R(1,12))==(-R(1,12),R(1,12))
    c1=S.diag(1,0);c2=S.diag(0,1)
    assert S.trace(c1)==S.trace(c2)
    assert covariance_work(D,c1)==R(1,12) and covariance_work(D,c2)==-R(1,12)
    x=(A['load'],a['cap']);y=(P['load'],p['cap'])
    assert finite_comparison([x],[y],c1,[0,0])['status']=='POSITIVE_CONDITIONAL'
    assert finite_comparison([x],[y,x],c1,[0,0])['status']=='NONPOSITIVE_CONDITIONAL'
    assert finite_comparison([x],[y],S.zeros(2),[0,0])['upper']==0
    # Identical measured covariance and identical total power; hidden
    # modes can reverse contrast. No real source is assigned these forms.
    H=S.diag(0,1,-1);M=S.Matrix([[1,0,0]])
    C1=S.diag(1,1,0);C2=S.diag(1,0,1)
    assert M*C1*M.H==M*C2*M.H and S.trace(C1)==S.trace(C2)
    assert covariance_work(H,C1)==1 and covariance_work(H,C2)==-1
    assert observed_objective(H,M)['status']=='OBJECTIVE_NOT_IDENTIFIED'
    assert observed_objective(S.diag(2,0,0),M)['observation_form']==S.Matrix([[2]])
    print('PASS abstract common-source load ledger, covariance contrast and free-passive dominance',flush=True)
if __name__=='__main__':fixture()
