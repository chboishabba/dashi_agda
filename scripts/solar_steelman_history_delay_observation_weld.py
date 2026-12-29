"""Conditional delayed-input observability and paid history return.
Explicitly charge both delayed history channels as L2 forcing, not a
fictional passive sink. Requires independently validated full-system
fundamental-solution gain and complete restored flight/source ledger.

If ||O Phi x0||² >= alpha E0, ||O x-O Phi x0|| <=k||f|| and
||f||² <= beta E0, then observed D/E0 >= max(0,alpha/2-k² beta).
"""
import sympy as S
from solar_steelman_history_observation_energy_weld import reverse

def delayed_observation(alpha,forcing_gain,forcing_energy_ratio):
    alpha,k,beta=map(S.Rational,(alpha,forcing_gain,forcing_energy_ratio))
    if min(alpha,k,beta)<0:raise ValueError('negative signed bound')
    raw=alpha/2-k*k*beta
    return dict(observed_energy_floor=max(S.S.Zero,raw),
                positive_floor=bool(raw>0),
                required_beta_below=(alpha/(2*k*k) if k else None),
                raw_floor=raw)

def return_with_delay(alpha,k,beta,source_ratio,flight_deficit,requested_q):
    observation=delayed_observation(alpha,k,beta)
    z=reverse(observation['observed_energy_floor'],source_ratio,flight_deficit,requested_q)
    z.update(observation=observation,
             status='CONDITIONAL_DELAY_PAID_RETURN' if z['admitted']
                    else 'DELAY_PAID_RETURN_GATE_NOT_MET')
    return z

def fixture():
    z=delayed_observation(1,S.Rational(1,2),S.Rational(1,4))
    assert z['observed_energy_floor']==S.Rational(7,16)
    assert not delayed_observation(S.Rational(1,10),1,1)['positive_floor']
    assert return_with_delay(1,S.Rational(1,10),S.Rational(1,100),0,0,S.Rational(9,10))['admitted']
    assert not return_with_delay(S.Rational(1,10),1,1,0,0,S.Rational(9,10))['admitted']
    print('PASS paid delay forcing, observation, flight and full-return reverse gate')
if __name__=='__main__':fixture()
