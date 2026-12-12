"""JMD/DASHI: exact algebraic initial-wall certificate for algebraic boundary exponents.
Original stationary chart factors and algebraic phase comparator are reused.
No assertion that arbitrary irrational-exponent inverse states are algebraic.
"""
from math import lcm
from check_loewner_wall_baker import wall_polynomial
from check_loewner_chart_admission import modulus,log_compare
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
    rational=all(g.is_Rational for p,g in factors)
    if rational:
        L=lcm(*(int(g.q) for p,g in factors))
        if 4*L>max_degree:return None
    r=S.Symbol('r',real=True);target=[(S.S.One,w)]
    w2=simp(w*S.conjugate(w))
    for ray in rays:
        eta=unit(ray)
        if rational:
            # Squared moduli of h(r*eta)^L and w^L; phase restores branch.
            D=S.prod((1-2*simp(S.re(eta*S.conjugate(p)))*r+r*r)**int(L*g) for p,g in factors)
            poly=S.Poly(S.expand(r**(2*L)-w2**L*D),r,extension=True)
        else:
            # Necessary Baker exceptional locus. A missing candidate
            # does NOT exclude a transcendental physical wall.
            poly=wall_polynomial(factors,eta,r,max_degree)
            if poly is None:continue
        assert not poly.is_zero
        for t in real_poly_roots(poly):
            if sg(t)<=0 or sg(1-t)<=0 or sg(t-lower)<0 or sg(upper-t)<0:continue
            point=simp(t*eta)
            if any(compare(difference(phase(factors,point),target,k),max_n)==0 for k in (-1,0,1)):
                if not rational:
                    terms=[(S.S.One,t),(-S.S.One,modulus(w))]
                    terms += [(-g,modulus(1-point/p)) for p,g in factors]
                    if log_compare(terms,max_n)!=0:continue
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
    # Constructed positive stationary boundary factors (see Baker locus checker).
    k=S.sqrt(2)/10;p=(1+I*S.sqrt(3))/2
    f=[(S.S.One,q(1,2)+k),(-S.S.One,q(1,2)+k),(p,q(1,4)-k),(S.conjugate(p),q(3,4)-k)]
    w=(S.sqrt(6)+S.sqrt(2)+I*(S.sqrt(6)-S.sqrt(2)))/6
    assert exact_wall(f,w,[1])==(q(1,2),S.S.One)
    assert exact_wall(f,-w,[1]) is None
    assert exact_wall(f,w/2,[1]) is None
    print('PASS 10 exact-wall, irrational witness, phase/magnitude rejection and degree admission controls')
if __name__=='__main__':main()
