"""JMD/DASHI: exact initial-wall certificate for rational boundary exponents.
Original stationary chart factors and algebraic phase comparator are reused.
No assertion that arbitrary irrational-exponent inverse states are algebraic.
"""
from math import lcm
import sympy as S
from check_loewner_algebraic_phase import (
    Unknown,simp,zero,sg,unit,phase,difference,compare,real_poly_roots,
    chart_factors,boundary_roots)


def exact_wall(factors,w,rays,lower=S.S.Zero,upper=S.S.One,max_degree=64,max_n=128):
    """Return (radius, unit ray), or None if no witness in this domain.
    None does not exclude a wall when exponent/degree admission fails.
    Requires validated factors and an exact algebraic chart point.
    """
    if zero(w):return None
    if not all(g.is_Rational for p,g in factors):return None
    L=lcm(*(int(g.q) for p,g in factors))
    if 4*L>max_degree:return None
    r=S.Symbol('r',real=True);target=[(S.S.One,w)]
    w2=simp(w*S.conjugate(w))
    for ray in rays:
        eta=unit(ray)
        # Squared moduli of h(r*eta)^L and w^L. Every factor is
        # strictly positive at 0<r<1; the phase check restores the branch.
        D=S.prod((1-2*simp(S.re(eta*S.conjugate(p)))*r+r*r)**int(L*g) for p,g in factors)
        poly=S.Poly(S.expand(r**(2*L)-w2**L*D),r,extension=True)
        assert not poly.is_zero
        for t in real_poly_roots(poly):
            if sg(t)<=0 or sg(1-t)<=0 or sg(t-lower)<0 or sg(upper-t)<0:continue
            point=simp(t*eta)
            if any(compare(difference(phase(factors,point),target,k),max_n)==0 for k in (-1,0,1)):
                return t,eta
    return None


def main():
    q=S.Rational;I=S.I
    one=[(S.S.One,S.S.One)];f=chart_factors(one,boundary_roots(one))
    x=q(1,4);w=x/(1+x)**2
    assert exact_wall(f,w,[1])==(x,S.S.One)
    assert exact_wall(f,w,[1],lower=q(1,3)) is None
    z=q(1,4)+I/8;assert exact_wall(f,simp(z/(1+z)**2),[1,-1]) is None
    # Actual non-antipodal source, two equal weights at +/- pi/3.
    p=(1+S.sqrt(3)*I)/2;drivers=[(p,S.S.One),(S.conjugate(p),S.S.One)]
    f=chart_factors(drivers,[-S.S.One,S.S.One])
    assert {g for _,g in f}=={q(1,2),q(3,2)}
    # Independently evaluate the positive real branch.
    w=simp(x*S.prod((1-x/p)**(-g) for p,g in f))
    assert exact_wall(f,w,[1])==(x,S.S.One)
    # The squared polynomial retains this wrong-sign root; phase rejects it.
    assert exact_wall(f,-w,[1]) is None
    assert exact_wall(f,w,[1],max_degree=4) is None
    unequal=[(S.S.One,S.S.One),(I,S.Integer(2))]
    f=chart_factors(unequal,boundary_roots(unequal))
    assert exact_wall(f,w,[1]) is None
    print('PASS 7 exact-wall, branch rejection and exponent/degree admission controls')
if __name__=='__main__':main()
