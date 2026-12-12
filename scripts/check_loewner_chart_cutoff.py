"""JMD/DASHI: compare a ray crossing with the exact chart magnitude.
Original angular fan and algebraic log comparison, no physical algebraicity.
Exact transcendental coincidence may remain unresolved.
"""
from functools import lru_cache
from fractions import Fraction as Q
import sympy as S
from check_loewner_algebraic_phase import (Unknown,simp,sg,zero,phase,difference,compare,critical_radii,unit)
from check_loewner_chart_admission import modulus,log_compare
from check_loewner_global_row_rank import rowset


def magnitude_sign(factors,w,eta,r,max_n=128):
    """sign(log|h(r eta)|-log|w|), for algebraic 0<=r<1."""
    if zero(r):return -1
    if sg(r)<=0 or sg(1-r)<=0 or zero(w):raise ValueError('ray magnitude admission')
    terms=[(S.S.One,r),(-S.S.One,modulus(w))]
    terms += [(-g,modulus(1-r*eta/p)) for p,g in factors]
    return log_compare(terms,max_n)


def crossing_before(phase_sign,mag_sign,a,b,steps=12):
    """One strictly monotone phase band, strict straddle at its ends.
    None is a retained coincidence/precision budget, never an exclusion.
    """
    sa,sb=phase_sign(a),phase_sign(b)
    if sa*sb>=0:raise ValueError('strict phase straddle required')
    for j in range(steps+1):
        if mag_sign(b)<=0:return True
        if mag_sign(a)>=0:return False
        if j==steps:return None
        m=simp((a+b)/2);sm=phase_sign(m)
        if sm==0:return mag_sign(m)<0
        if sm==sa:a=m
        else:b=m
    return None


def refine_rows(drivers,factors,w,lo,hi,rays,lower,upper,max_n=128,steps=12):
    """Tighten certified visited-row bounds on the ambiguous radius band.
    rays must be the original CCW fan; lo/hi are certified disk radii.
    The lower-radius orbit must already contain the late open sector.
    """
    if sg(lo)<=0:return lower,upper
    if sg(hi-lo)<=0 or sg(1-hi)<=0:return lower,upper
    known=set(lower);possible=set(lower);outer=set(upper)
    target=[(S.S.One,w)];N=len(rays)
    for j,ray in enumerate(rays):
        eta=unit(ray);adj=set(rowset(('sectors',tuple(rays),((j-1)%N,j))))
        if adj<=known or not adj<=outer:continue
        crit=critical_radii(drivers,eta,hi)
        if crit is None:continue
        ends=[S.S.Zero]+crit+[hi]
        @lru_cache(None)
        def mag(r):return magnitude_sign(factors,w,eta,r,max_n)
        def record(v):
            if v is not False:possible.update(adj)
            if v is True:known.update(adj)
        for k in range(-2,3):
            @lru_cache(None)
            def ps(r):return compare(difference(phase(factors,simp(r*eta),eta),target,k),max_n)
            signs=[ps(r) for r in ends]
            for i,(sa,sb) in enumerate(zip(signs,signs[1:])):
                if sa*sb>=0:continue
                a,b=ends[i],ends[i+1]
                if sg(b-lo)<=0:continue
                if sg(a-lo)<0:
                    sm=ps(lo)
                    if sm==0:record(mag(lo)<0);continue
                    if sm==sb:continue # root strictly below the retained lower radius
                    a=lo
                record(crossing_before(ps,mag,a,b,steps))
            for i in range(1,len(ends)-1):
                if signs[i]==0 and signs[i-1]*signs[i+1]<0 and sg(ends[i]-lo)>=0:
                    record(mag(ends[i])<0)
    assert set(lower)<=known<=possible<=outer
    return sorted(known),sorted(possible)


def main():
    from check_loewner_algebraic_phase import boundary_roots,chart_factors,visit
    from check_loewner_chart_history import fan_to
    from check_loewner_global_row_rank import RAYS
    q=S.Rational
    # Exact noninvariant initial wall: a root at target magnitude is excluded.
    D=[(S.I,S.S.One)];f=chart_factors(D,boundary_roots(D));x=q(1,4)
    w=simp(x/(1+x/S.I)**2);lo=x-q(1,1024);hi=x+q(1,1024)
    L=rowset(fan_to(D,f,w,lo,RAYS));U=rowset(fan_to(D,f,w,hi,RAYS))
    assert L!=U
    a,b=refine_rows(D,f,w,lo,hi,RAYS,L,U)
    assert a==b==rowset(visit(D,f,x,RAYS))
    # Two actual unequal non-antipodal drivers: irrational gamma, same
    # target direction, distinct chart magnitudes straddling a ray crossing.
    D=[(S.S.One,S.S.One),(S.I,S.Integer(2))];f=chart_factors(D,boundary_roots(D))
    assert any(not g.is_Rational for p,g in f)
    for w,expected in [(q(1,8)+S.I/32,False),(q(1,2)+S.I/8,True)]:
        def ps(r):return compare(difference(phase(f,r,S.S.One),[(S.S.One,w)]))
        def ms(r):return magnitude_sign(f,w,S.S.One,r)
        assert ps(S.S.Zero)*ps(q(1,2))<0
        assert crossing_before(ps,ms,S.S.Zero,q(1,2)) is expected
    assert crossing_before(lambda r:sg(r-q(1,3)),lambda r:sg(r-q(1,3)),S.S.Zero,S.S.One,0) is None
    print('PASS actual initial wall, two irrational-exponent crossing cuts and unresolved coincidence')
if __name__=='__main__':main()
