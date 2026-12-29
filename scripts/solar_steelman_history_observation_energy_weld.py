"""Same-state paid observation/energy reverse weld. Conditional on real
integrated output-dissipation, independently capped source work and exact
restored flight/history ledger. No fabricated source or continuum PASS.

E(T)+D+L=E(0)+S, D>=alpha E0, S<=sigma E0, L>=-ell E0.
Therefore E(T)<=(1-alpha+sigma+ell)E0. Requested rational q<1 is
an energy-norm return cap if q² >=1-alpha+sigma+ell.
"""
import sympy as S

def reverse(alpha,sigma,flight_deficit,requested_q):
    alpha,sigma,ell,q=map(S.Rational,(alpha,sigma,flight_deficit,requested_q))
    if not(0<=alpha and sigma>=0 and ell>=0 and 0<=q<1):
        raise ValueError('positive signed budget or strict target invalid')
    cap=1-alpha+sigma+ell
    if cap<0:raise ValueError('independently supplied inequalities incompatible')
    admit=q*q>=cap
    return dict(energy_cap=cap,requested_bound=q,
                admitted=bool(admit),needed_alpha=1+sigma+ell-q*q,
                maximum_source_plus_flight_slack=alpha+q*q-1,
                status='CONDITIONAL_PAID_RETURN_CONTRACTION' if admit
                       else 'PAID_RETURN_BUDGET_NOT_MET')

def fixture():
    q=S.Rational(3,4)
    z=reverse(S.Rational(3,4),S.Rational(1,10),S.Rational(1,20),q)
    assert z['admitted'] and z['energy_cap']==S.Rational(2,5)
    assert not reverse(S.Rational(1,10),S.Rational(1,10),0,q)['admitted']
    try:reverse(2,0,0,q)
    except ValueError:pass
    else:raise AssertionError('inconsistent negative energy bound admitted')
    print('PASS signed observed damping, paid source and flight return reverse margin')
if __name__=='__main__':fixture()
