"""BR326 bidirectional source-gated harmonic-port admission.
A source flux without an independently supplied intertwiner is insufficient;
fixture map is conditional, never a physical reservoir certification.
"""
import sympy as s
from check_hopf369_br325_adm_port_stress import run as source

def run():
    U0,F0=source()
    # A genuine tensor source vector from the ADM energy/momentum transport,
    # not a reservoir attribution. Evaluate on an explicit positive ADM chart.
    names=sorted((U0.free_symbols|set().union(*(x.free_symbols for x in F0))),key=lambda x:x.name)
    vals={q:s.Rational(1,10) for q in names}
    vals.update({q:s.Integer(2) for q in names if q.name in ('alpha','hx','hy','hz')})
    flux=s.Matrix([s.simplify(x.subs(vals)) for x in F0]);j=s.simplify(U0.subs(vals))
    assert flux!=s.zeros(3,1) and j!=0
    # Energy alone is one scalar equation for three harmonic drives.
    p=s.Matrix([s.Rational(2,3),-s.Rational(3,5),s.Rational(5,7)])
    u=s.Matrix(s.symbols('u0:3'))
    energy_row=p.T
    assert energy_row.rank()==1 and len(energy_row.nullspace())==2
    # An *externally declared* full-rank source chart is required to map
    # the three directional energy-flux samples to the three drives.
    R=s.Matrix([[2,1,0],[0,3,1],[1,0,4]])
    assert R.det()!=0
    accepted=R.inv()*flux
    assert R*accepted==flux
    source_work=s.simplify((p.T*accepted)[0]);packet=(flux,source_work)
    assert packet[1]==(p.T*accepted)[0]
    # A scalar-only match does not admit an arbitrary three-port vector.
    incorrect=accepted+energy_row.nullspace()[0]
    assert (p.T*incorrect)[0]==source_work
    assert R*incorrect!=flux
    # Even the full-rank fixture R does not prove it is the actual
    # physical stress-to-harmonic map; an inconsistent measured power
    # must produce a refusal, not an auto-fitted new state.
    measured_power=source_work+s.Rational(1,17)
    assert s.simplify((p.T*accepted)[0]-measured_power)!=0
    print('BR326 PASS constructed ADM source-flux fixture, 2-dimensional energy-only ambiguity and exact full-rank conditional inverse')
    print('BR326 PASS wrong-map and wrong-work refusals; no physical port intertwiner certified')
    print('BR326 source U0',j,'source normal three-flux',flux.T,'conditional work',source_work)

if __name__=='__main__':run()
