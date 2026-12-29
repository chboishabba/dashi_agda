"""Higher moment observation fibre for nonlinear phase readouts.
Abstract ensembles and exact PSD certificates only. No physical source
distribution, atmospheric response or loaded work inferred.
"""
import sympy as S
from solar_earth_resonance_hyperfabric import harmonic,monomials
from solar_earth_observation_certificate import certificate,witness

def conj(k):return (k[1],k[0],k[3],k[2])
def add(k,j):return tuple(a+b for a,b in zip(k,j))

def common_clock_moment(k,u,v):
    """Uniform abstract common phase orbit, with equal global sign
    branches. Exact expectation of indexed monomial, not measured
    stationarity or a model of ionospheric forcing."""
    if len(k)!=4 or any(type(i)!=int or i<0 for i in k):raise ValueError('monomial')
    u,v=map(S.sympify,(u,v))
    if u.has(S.Float) or v.has(S.Float):raise ValueError('exact amplitudes')
    if harmonic(k)!=0 or sum(k)%2:return S.S.Zero
    return S.simplify(u**k[0]*S.conjugate(u)**k[1]*v**k[2]*S.conjugate(v)**k[3])

def lift(features,moment):
    """Uncentered Gram moment E[f f^H]; do not silently center.
    Repeated monomial products share the same moment key."""
    ids=list(features)
    if not ids or len(ids)!=len(set(ids)) or any(len(k)!=4 or any(type(i)!=int or i<0 for i in k) for k in ids):
        raise ValueError('feature chart')
    keys={(i,j):add(k,conj(l)) for i,k in enumerate(ids) for j,l in enumerate(ids)}
    cache={k:S.sympify(moment(k)) for k in set(keys.values())}
    M=S.Matrix(len(ids),len(ids),lambda i,j:cache[keys[i,j]])
    if M.has(S.Float) or M!=M.H or M.is_positive_semidefinite is not True:
        raise ValueError('exact PSD moment chart')
    return M

def polynomial_readout(features,D):
    """Recover exact signed coefficients of f^H D f. This is the
    adjoint of the moment lift. Multiple Gram entries with the same
    monomial are summed, never treated as independent observations."""
    D=S.Matrix(D);ids=list(features)
    if D.shape!=(len(ids),len(ids)) or D!=D.H or D.has(S.Float):raise ValueError('Hermitian readout')
    co={}
    for i,k in enumerate(ids):
        for j,l in enumerate(ids):
            q=add(conj(k),l)
            co[q]=co.get(q,S.S.Zero)+D[i,j]
    return {k:w for k,v in co.items() if (w:=S.simplify(v))!=0}

def fixture():
    R=S.Rational;z=(1+S.I)/S.sqrt(2)
    m0=lambda k:common_clock_moment(k,1,1)
    m1=lambda k:common_clock_moment(k,1,z)
    # These are two realizable abstract phase ensembles, not arbitrary
    # PSD matrices. All moments through degree nine coincide.
    assert all(m0(k)==m1(k) for k in monomials(9))
    raw=[(1,0,0,0),(0,0,1,0)]
    assert lift(raw,m0)==lift(raw,m1)==S.eye(2)
    w=(3,0,0,2);features=[w,conj(w)]
    C0,C1=lift(features,m0),lift(features,m1)
    assert C0==S.ones(2) and C1==S.Matrix([[1,-1],[-1,1]])
    assert m0(w)==m1(w)==0
    D=S.Matrix([[0,R(7,4)],[R(7,4),0]])
    assert polynomial_readout(features,D)=={(6,0,0,4):R(7,4),(0,6,4,0):R(7,4)}
    obs=[(S.eye(2),2,2)]
    lo=certificate(D,obs,[-R(7,4)],'lower')
    hi=certificate(D,obs,[R(7,4)],'upper')
    assert lo['bound']==-R(7,2) and hi['bound']==R(7,2)
    assert witness(D,obs,C0)==hi['bound'] and witness(D,obs,C1)==lo['bound']
    # PSD is only necessary for an unknown moment matrix. A valid
    # higher moment distribution requires consistency, support and
    # a representing measure; no general converse asserted.
    print('PASS equal low moments, opposite tenth-order readout, exact lifted bounds',flush=True)
if __name__=='__main__':fixture()
