#!/usr/bin/env python3
"""W79 geometry/receiver cuts; conditional models, not raw experimental replay."""
from fractions import Fraction as Q
import json, math
import sympy as s


def main():
    # Curl-free column: potential -a*z*S(r), both force components retained.
    r,z,a=s.symbols('r z a',real=True); S=s.Function('S')(r)
    phi=-a*z*S
    ar,az=-s.diff(phi,r),-s.diff(phi,z)
    assert s.simplify(s.diff(ar,z)-s.diff(az,r))==0
    assert s.simplify(s.diff(ar,r)+ar/r+s.diff(az,z)-a*z*(s.diff(S,r,2)+s.diff(S,r)/r))==0
    # Finite signed compact source kernel and its Lipschitz bound.
    x,y,d=s.symbols('x y d',real=True); v=s.Matrix([x,y,d]); n=s.symbols('n',positive=True)
    H=s.eye(3)/n**3-3*v*v.T/n**5
    assert all(s.simplify(t.subs(d**2,n**2-x**2-y**2))==0 for t in H*v+2*v/n**3)
    R=Q(11,80); L=Q(3); width=Q(1,50); z1=Q(1); z2=Q(3)
    ratio=(z1+R)**3/((z1-R)*(z2-R)**2)
    assert ratio<Q(1,4)
    # Geometry of finite differences: same mean contrast implies loop closure.
    lateral=L/(2*width);assert lateral==75
    # Static support vs gravitational lapse: common mass-scaled pickup is confounded.
    # Unknowns g, nongrav freefall force/m, pressure coefficient, common balance bias.
    m=s.Matrix([[1,1,1,1],[1,1,2,1],[1,1,0,0],[1,0,0,0]])
    assert m[:2,:].rank()==2 and m[:3,:].rank()==3 and m.det()!=0
    # Massive scalar dispersion: drive and second harmonic below chosen mass gap.
    c=299792458; G=Q('6.67430e-11'); g=Q('9.80665'); mu=Q(1,5)
    freq=float(mu)*c/(2*math.pi*float(R))
    assert freq>2*3.8e6
    values=[]
    for frac in (Q(1,200),Q(21,1000)):
        acc=frac*g
        values.append(dict(fraction=str(frac),lateral_g=str(lateral*frac),
            signed_source_TV_J=str(acc*c*c*(L-R)**2/G),
            asymmetry_TV_J=str(acc*c*c*(L-R)**3/(4*G*R)),
            differential_clock_fraction=str(acc*L/c**2)))
    out=dict(positive_source_ratio_3m_to_1m=str(ratio),lateral_factor=str(lateral),
        disk_radius_m=str(R),hypothetical_W69_gap_Hz=freq,
        fundamental_3p8MHz_lambda_m=c/3.8e6,
        evanescent_decay_length_2harmonic_m=1/math.sqrt((float(mu/R))**2-(2*math.pi*7.6e6/c)**2),
        receiver_ranks=[2,3,4],targets=values,raw_experimental_replay=False)
    print(json.dumps(out,indent=2))


if __name__=='__main__':main()
