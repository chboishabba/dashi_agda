"""Paid passive-material damping reverse weld on EXISTING 48-cell two-band orbit.
Adding -gamma H z changes the orbit unless +gamma H z_star(t) is paid.
Exact required MEAN extra compensator work is gamma*(||z1||H^2+||z2||H^2).
This is a conditional modified model, not the original physical response.
"""
import sympy as S

def orbit_cost(m,a,gamma=1):
    gamma=S.Rational(gamma)
    if gamma<0:raise ValueError('negative damping coefficient')
    H=S.Matrix(m['H'])
    if H.rows!=H.cols or H!=H.T or H.rows!=147 or len(a['models'])!=48:
        raise ValueError('wrong original material geometry')
    by={}
    for w in (1,2):
        re,im=a['data'][w][0]
        re,im=map(S.Matrix,(re,im))
        v=(re.T*H*re)[0]+(im.T*H*im)[0]
        if not v.is_Rational or v<0:raise ValueError('nonrational/negative energy')
        by[w]=v
    total=by[1]+by[2]
    if total<=0:raise ValueError('zero original orbit')
    h=(1+S.I)/S.sqrt(2)
    assert S.simplify(h*S.conjugate(h)-1)==0
    return dict(omega1=by[1],omega2=by[2],kinetic_mean=total,
                gain=gamma,mandatory_extra_source_work=gamma*total)

def reverse_gain(cost,independently_paid_extra_work):
    cost,cap=map(S.Rational,(cost,independently_paid_extra_work))
    if cost<=0 or cap<0:raise ValueError('invalid independent extra work')
    return dict(gamma_cap=cap/cost,zero_source_requires_zero_gain=cap==0,
                independent_source_payment_required=True)

def relative_energy_ledger(H,K,z,zstar):
    """Compensator maintains zstar but perturbation has -delta.T K delta."""
    H,K,z,zstar=map(S.Matrix,(H,K,z,zstar))
    if H!=H.T or K!=K.T or H.rows!=K.rows or z.shape!=zstar.shape!=(H.rows,1):
        raise ValueError('incompatible material states')
    delta=z-zstar
    effort=-K*z+K*zstar
    assert S.expand((delta.T*effort)[0]+(delta.T*K*delta)[0])==0
    return (delta.T*K*delta)[0]

def fixture():
    H=S.eye(2);K=S.diag(1,2)
    z=S.Matrix(S.symbols('u v',real=True))
    star=S.Matrix(S.symbols('a b',real=True))
    q=relative_energy_ledger(H,K,z,star)
    assert S.expand(q-(z[0]-star[0])**2-2*(z[1]-star[1])**2)==0
    assert reverse_gain(5,1)['gamma_cap']==S.Rational(1,5)
    assert reverse_gain(5,0)['zero_source_requires_zero_gain']
    print('PASS exact paid material compensation and relative-energy reverse budget')
if __name__=='__main__':fixture()
