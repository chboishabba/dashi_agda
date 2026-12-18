"""Smoothing-first finite return with exact embedded power profile.

Existing smoothing proof is reused, but powers are bounded directly in the
compatible ambient section norm instead of raising a pessimistic one-step norm.
All numerical trace and continuous-history errors remain external paid inputs.
"""
import sympy as S

def inf(M):
    return max((sum(abs(v) for v in M.row(i)) for i in range(M.rows)),default=S.Integer(0))

def rational(v):
    x=S.sympify(v)
    if x.is_Rational is not True:raise TypeError('exact rational bound required')
    return x

def finite_power_profile(M,U,V,J,p,endpoint_majorant=None):
    """c_j bounds ||(V M U)^j|| in ||Jz||_inf; c_0=1.
    U,V are the existing compatible section embedding/left inverse.
    J begins with U, so ||U z|| <= ||J z|| and V U=I.
    Direct embedded row bounds may be much sharper than ||J A^j|| ||V||.
    """
    if not isinstance(p,int) or p<1:raise ValueError('positive integer power')
    if M.rows!=M.cols or M.rows!=U.rows or V.shape!=(U.cols,U.rows):
        raise ValueError('section shape')
    if J.cols!=U.cols or J[:U.rows,:]!=U or V*U!=S.eye(U.cols):
        raise ValueError('incompatible section embedding')
    if not all(v.is_Rational for X in (M,U,V) for v in X):
        raise TypeError('rational section matrices required')
    if endpoint_majorant is None:
        if not all(v.is_Rational for v in J):raise TypeError('algebraic readback needs paid majorant')
        readback=lambda P:inf(J*P)
    else:
        r=rational(endpoint_majorant)
        if r<0:raise ValueError('negative endpoint majorant')
        readback=lambda P:max(1,r)*inf(U*P)
    A=V*M*U;power=S.eye(A.rows);bounds=[S.Integer(1)];left=inf(V)
    for j in range(1,p+1):
        power=power*A
        bounds.append(min(readback(power)*left,readback(power*V)))
    return dict(A=A,norm=bounds[1],power=bounds[-1],profile=bounds)

def contraction_profile(profile,return_norm,output_error,step_error):
    """T^(p+1) via first exact smoothing return then p finite powers.
    E_0 <= e; E_(j+1) <= g E_j + (e+u) g c_j.
    This uses the entire initial history, not samples of an arbitrary history.
    """
    c=list(map(rational,profile));g,e,u=map(rational,(return_norm,output_error,step_error))
    if len(c)<2 or c[0]!=1 or min(c+[g,e,u])<0:raise ValueError('invalid norm bounds')
    p=len(c)-1
    k=g*sum(g**(p-1-j)*c[j] for j in range(p))
    base=c[-1]*g;cap=base+g**p*e+(e+u)*k
    return dict(bound=cap,contracting=bool(cap<1),margin=1-cap,
                max_step_error=(1-base-(g**p+k)*e)/k if k>0 else None,
                max_output_error=(1-base-k*u)/(g**p+k) if g**p+k>0 else None,
                power_profile=c)

def reverse_return(profile,output_error,step_error,steps=32):
    """Bracket the strict return-norm threshold with errors held fixed.
    The cap is monotone in g; this is a budget, not evidence of a norm.
    """
    c=list(map(rational,profile));e,u=map(rational,(output_error,step_error))
    if len(c)<2 or c[0]!=1 or min(c+[e,u])<0 or steps<1:
        raise ValueError('invalid reverse budget')
    if c[-1]==0 and e==u==0:
        return dict(unbounded=True,admitted_lower=None,refused_upper=None)
    v=max(c[-1],e+u)
    lo=S.S.Zero;hi=max(S.S.One,1/v)
    cap=lambda g:contraction_profile(c,g,e,u)['bound']
    if cap(hi)<1:raise AssertionError('missing reverse upper bracket')
    for _ in range(steps):
        mid=(lo+hi)/2
        if cap(mid)<1:lo=mid
        else:hi=mid
    return dict(unbounded=False,admitted_lower=lo,refused_upper=hi)

def fixture():
    z=reverse_return([1,S.Rational(1,2)],0,0)
    assert z['admitted_lower']<2<=z['refused_upper']
    assert reverse_return([1,0],0,0)['unbounded']
    # Nilpotent shear: large one-step norm, exact two-step cancellation.
    M=S.Matrix([[0,10],[0,0]]);I=S.eye(2)
    f=finite_power_profile(M,I,I,I,2)
    assert f['profile']==[1,10,0]
    assert contraction_profile(f['profile'],10,S.Rational(1,1000),S.Rational(1,1000))['contracting']
    assert not contraction_profile(f['profile'],10,S.Rational(1,10),0)['contracting']
    U=S.Matrix([[1],[1]]);V=S.Matrix([[1,0]]);J=U.col_join(S.Matrix([[2]]))
    f=finite_power_profile(S.eye(2)/4,U,V,J,2)
    assert f['profile']==[1,S.Rational(1,2),S.Rational(1,8)]
    try:finite_power_profile(S.eye(2),U,S.zeros(1,2),J,1)
    except ValueError:pass
    else:raise AssertionError('bad left inverse admitted')
    print('PASS exact embedded power-profile and smoothing reverse-budget controls')
if __name__=='__main__':fixture()
