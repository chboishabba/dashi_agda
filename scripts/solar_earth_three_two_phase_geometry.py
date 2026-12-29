"""Exact normalized 3:2 phase and signed-wave controls.
Classical Fourier orthogonality, phase resonance and action bookkeeping.
No physical planetary modulation operator, pump, site or hardware inferred.
"""
import sympy as S

def multiply(a,b):
    r={}
    for i,x in a.items():
        for j,y in b.items():r[i+j]=r.get(i+j,0)+x*y
    return {k:S.expand(v) for k,v in r.items()}

def power(a,n):
    if type(n)!=int or n<0:raise ValueError('nonnegative integer degree')
    r={0:S.S.One}
    for _ in range(n):r=multiply(r,a)
    return r

def mean_product(p,q):
    """Mean of cos(2t+phi)^p cos(3t+psi)^q on common period.
    Independent formal phase phasors u,v; no floating quadrature."""
    u,v=S.symbols('u v',nonzero=True)
    a={2:u/2,-2:1/(2*u)};b={3:v/2,-3:1/(2*v)}
    return S.expand(multiply(power(a,p),power(b,q)).get(0,0))

def orbit():
    """Lower phase sampled once per upper period. Exact C3 character."""
    z=(-1+S.I*S.sqrt(3))/2
    values=[S.expand(z**(2*j)) for j in range(3)]
    assert S.simplify(sum(values))==0
    return values

def phase_weighted(weights):
    """Abstract signed phase observable. Unequal weights are supplied
    response/history data; not predicted transport or duty cycle."""
    w=list(map(S.sympify,weights))
    if len(w)!=3 or any(a.is_nonnegative is not True for a in w) or sum(w)!=1:
        raise ValueError('normalized nonnegative weights')
    return S.expand(sum(a*b for a,b in zip(w,orbit())))

def signed_flux(up,down):
    """Same real power-normalized reciprocal wave chart.
    Interference in effort and flow separately is not net flux."""
    a,b=map(S.sympify,(up,down))
    return S.expand((a+b)*(a-b))

def action_exchange(j):
    """Ideal closed 3 low <-> 2 high action event.
    Mode energies proportional to 2 and 3. Nonnegative populations,
    actual interaction existence and coupling coefficient separate."""
    j=S.sympify(j)
    dl,dh=-3*j,2*j
    assert S.expand(2*dl+3*dh)==0
    return dl,dh

def fixture():
    u,v=S.symbols('u v',nonzero=True)
    # Quadratic average has no phase-dependent cross-frequency term.
    assert mean_product(1,1)==0
    for p in range(5):
        for q in range(5-p):
            assert not mean_product(p,q).has(u,v)
    # First phase-dependent polynomial product is degree five.
    assert S.expand(mean_product(3,2)-(u**3/v**2+v**2/u**3)/32)==0
    assert phase_weighted([S.Rational(1,3)]*3)==0
    assert phase_weighted([1,0,0])==1
    a,b=S.symbols('a b',real=True)
    assert signed_flux(a,b)==a*a-b*b
    assert signed_flux(b,a)==-signed_flux(a,b)
    assert signed_flux(a,a)==0
    j=S.symbols('j',real=True);assert action_exchange(j)==(-3*j,2*j)
    print('PASS exact 3:2 selection, C3 cancellation, signed flux and ideal action balance',flush=True)
if __name__=='__main__':fixture()
