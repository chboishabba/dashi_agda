"""Observation-only natural-event discriminators, not an event replay.
Exact algebra for spectral flux and restored paired work; no actuator model.
"""
import json
from fractions import Fraction as F
from pathlib import Path
import sys
import sympy as s


def run():
    checks=0
    # One transverse E/H pair, RMS cross-spectrum: same autospectra,
    # different signed flux. PSD condition is the covariance determinant.
    for a in (1,2,4,8):
        for b in (1,3,9):
            for rho in (F(-1),F(-1,2),F(0),F(1,2),F(1)):
                ee,hh=F(a*a),F(b*b); eh=rho*a*b
                assert ee*hh-eh*eh>=0; checks+=1
                assert abs(eh)<=a*b; checks+=1
    # A matched E/H spectral power increase does not determine real flux.
    x,y=s.symbols('x y',real=True)
    for phase in (1,-1,s.I,-s.I):
        e=x; h=phase*y
        assert s.simplify(e*s.conjugate(e)-x*x)==0;checks+=1
        assert s.simplify(h*s.conjugate(h)-y*y)==0;checks+=1
        assert s.simplify(s.re(e*s.conjugate(h))-s.re(phase)*x*y)==0;checks+=1
    # Paired event/control histories, source work signed, losses nonnegative.
    # For each history L = I+N+D-Q-dU. Contrast late-window work separately.
    I,N,D,Q,U=s.symbols('I N D Q U',real=True)
    v=s.Matrix([I,N,D,Q,U]); w=s.Matrix([[1,1,1,-1,-1]])
    z=s.Matrix(s.symbols('dI dN dD dQ dU',real=True))
    assert s.expand((w*(v+z)-w*v-w*z)[0])==0;checks+=1
    # Four histories: impulse alone, continuing source alone, both, neither.
    v00,v01,v10,v11=[s.Matrix(s.symbols(f'{p}0:5',real=True)) for p in ('a','b','c','d')]
    contrast=v11-v10-v01+v00
    assert s.expand((w*v11-w*v10-w*v01+w*v00-w*contrast)[0])==0;checks+=1
    # Residual stored energy is a real possible explanation of late load work.
    # Source-free, passive interval: L+Q=U_start-U_end <= U_start.
    u0,u1,q=s.symbols('u0 u1 q',nonnegative=True)
    load=u0-u1-q
    assert s.simplify(u0-load-u1-q)==0;checks+=1
    # No source attribution from a field PSD; ratio of noise-band sums
    # follows from the paper's SNR definition, not a causal inversion.
    a0,a1,n0,n1=s.symbols('a0 a1 n0 n1',positive=True)
    r0=2*a0/n0;r1=2*a1/n1
    assert s.simplify((a1/a0)*(r0/r1)-n1/n0)==0;checks+=1
    # Native instrument intervals imply these bins only if metadata agrees.
    fs=F(1,1)/F(8,1000); bins=fs/256
    assert fs==125 and bins==F(125,256);checks+=1
    assert F(1,1)/F(80,1000000)==12500;checks+=1
    return {'scope':'EXACT_OBSERVATION_DISCRIMINATORS_NOT_RAW_EVENT_REPLAY','checks':checks,'ulf_candidate_sample_rate_Hz':int(fs),'ulf_candidate_bin_spacing_Hz':float(bins),'vlf_interval_implied_rate_Hz':12500,'physical_admission':False}


if __name__=='__main__':
    result=run(); print(json.dumps(result,indent=2))
    if len(sys.argv)>1: Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+'\n')
