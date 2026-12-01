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
