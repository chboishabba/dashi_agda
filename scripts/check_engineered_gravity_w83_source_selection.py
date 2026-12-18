#!/usr/bin/env python3
"""W83: passive exterior scattering, Earth orbit and source/receiver comparators.
Conditional analytic/numerical checks; not a fitted orbit or apparatus replay.
"""
import argparse,json,math
from pathlib import Path
import numpy as np
import sympy as s
from scipy.optimize import brentq
G=6.67430e-11;c=299792458.;g=9.80665;R=6371000.;mu0=4*math.pi*1e-7

def shell(a,x):
    # Literal massless constant-K W26/29 shell; exact radial basis r,r^-2.
    K=np.array([[1.,-x],[-x,1+x*x]]); I=np.eye(2);Ki=np.linalg.inv(K)
    U=(2*I+Ki+a**3*(I-Ki))/3
    P=K@(2*I+Ki-2*a**3*(I-Ki))/3
    L=P@np.linalg.inv(U); S=np.linalg.solve(L+2*I,I-L)
    v=np.linalg.solve(P+2*U,3*I[:,0]);t=9/(9+2*(1-a**3)*x*x)
    assert np.allclose(v,[t,0],atol=1e-9)
    assert abs(S[0,0]-(1-t)/2)<1e-9
    assert np.allclose(S[:,0],U@v-I[:,0],atol=1e-9)
    assert np.allclose(L,L.T,atol=1e-9) and min(np.linalg.eigvalsh(L))>0
    assert max(abs(np.linalg.eigvalsh(S)))<=1+1e-10
    return S[:,0].tolist()

def earth(length):
    z=R/length
    # alpha surface for uniform density with fundamental force ratio 1/3.
    if z<.001: return (1-2*z*z/5+z**3/3-6*z**4/35)/3
    return (1+z)*(z-1+(z+1)*math.exp(-2*z))/(2*z**3)

def main():
    l=s.symbols('l',nonnegative=True); w=(1-l)/(2+l)
    assert s.simplify(w+1-3/(l+2))==0 and s.simplify(s.Rational(1,2)-w-3*l/(2*(l+2)))==0
    # Both epicyclic frequencies in the same Yukawa exterior potential.
    r,k,a,GM=s.symbols('r k a GM',positive=True)
    V=-GM*(1+a*s.exp(-k*r))/r
    Om=s.diff(V,r)/r;kap=s.diff(V,r,2)+3*Om
    assert s.simplify(Om-kap-GM*a*k*k*s.exp(-k*r)/r)==0
    rng=np.random.default_rng(369)
    for _ in range(1000):
        A=rng.normal(size=(4,4));L=A.T@A;S=np.linalg.solve(L+2*np.eye(4),np.eye(4)-L)
        e=np.linalg.eigvalsh(S);assert min(e)>=-1-1e-12 and max(e)<=.5+1e-12
    shellrows=[dict(a=a,x=x,scatter=shell(a,x)) for a in (.3,.5,.8) for x in (0.,1.,3.,6.,30.)]
    b=math.hypot(.1375,.005);z=3.;dipole=2*(b/z)**3
    lam=6081000.; y=R/lam; observed_alpha=1e-10 # conservative rounded 2014 systematic scale, not a confidence interval
    surface=observed_alpha*(1+y)*math.exp(-y); predicted=earth(lam); effective=predicted/((1+y)*math.exp(-y))
    rows=[]
    for frac in (.0005,.005,.021,.1848347378312281):
        min_range=2*R*frac/(1-frac)
        exact_range=brentq(lambda L:earth(L)/(1+earth(L))-frac,1e3,1e10)
        rows.append(dict(target_fraction=frac,uniform_earth_range_necessary_m=min_range,uniform_earth_range_root_m=exact_range,
            sphere_radius_if_all_incident_g_m=z*(frac/2)**(1/3),sphere_radius_if_scalar_quarter_m=z*(2*frac)**(1/3),attenuation_radius_if_all_incident_g_m=z*frac**(1/3),attenuation_radius_if_scalar_quarter_m=z*(4*frac)**(1/3)))
    # W33 literal Hopf tide and ADM bound at small target; not a uniform acceleration.
    T=.005*g;L=1.;eps2=9*T*L*L/(208*c*c);qmax=16*eps2/9
    E0=9*math.pi/832*c*c*T*L**3/G
    # For eps² <= 2 eps2, Q<=qmax and the target lies between 0 and the upper endpoint.
    from fractions import Fraction as F
    qexact=16*F(9)*F("0.04903325")/(9*208*299792458**2)
    assert 2*(1-qexact)**2>1 and (1-qexact)**-3-1<4*qexact
    # W33 BR280 central positive Ricci increment, kappa=1, no AF energy.
    e=1/2000;Q=1/375000;B=64*e*e
    low=B/(1+Q)**8;high=B*(1+2*(1-(1+Q)**-8)/(1-B))
    Llo=c*math.sqrt(low/(2*T));Lhi=c*math.sqrt(high/(2*T))
    # Ordinary source comparators: not actual instrument parameters.
    p8=8*133.322387415;rhoair=1.2;rho_sample=1000.;pressure=101325.;drho=rhoair*p8/pressure
    # A decrease in pressure/density gives a positive apparent weight increment.
    conventional=[]
    for frac in (.005,.021):
        a=frac*g;mass=.01;area=1e-4;wrot=5000*2*math.pi/60
        conventional.append(dict(target_fraction=frac,force_10g_N=mass*a,ideal_flow_speed_m_s=math.sqrt(2*mass*a/(rhoair*area)),
            equivalent_AC_support_displacement_m=a/wrot**2,static_tilt_rad=math.acos(1-frac),B_dBdz_for_mass_chi_1e_8_T2_m=mu0*a/1e-8,
            apparent_weight_increase_from_pressure_drop_fraction=drho/rho_sample))
    out=dict(shell= shellrows,passive_dipole_fraction_at_3m=dipole,passive_total_fraction_quarter=dipole/4,passive_attenuation_fraction_at_3m=dipole/2,passive_attenuation_total_quarter=dipole/8,
        earth_lageos=dict(range_m=lam,exterior_alpha_comparator=observed_alpha,scalar_surface_ratio_cap=surface,
            uniform_universal_surface_ratio=predicted,uniform_universal_exterior_alpha=effective),reverse_targets=rows,
        G3=dict(local_tide_s_2=T,scale_m=L,epsilon_leading=math.sqrt(eps2),Q_upper=qmax,ADM_leading_J=E0,
                relative_error_bound=4*qmax,axial_tide_ratio=-5/13,interval_27p5s_crossing_times=27.5*c/L),
        G4=dict(local_Rnn_increment_s_2=T,scale_interval_m=[Llo,Lhi],background_Rnn_interval_s_2=[.75*c*c/Lhi**2,.75*c*c/Llo**2],
                background_density_interval_J_m3=[.75*c**4/(8*math.pi*G*Lhi**2),.75*c**4/(8*math.pi*G*Llo**2)]),
        conventional=conventional,copper_skin_depth_3p8MHz_m=math.sqrt(2/(mu0*5.8e7*2*math.pi*3.8e6)),physical_calibration=False,raw_experiment_replay=False)
    assert dipole<.0002 and surface<1e-10 and effective>.3
    p=argparse.ArgumentParser();p.add_argument('--receipt',required=True);args=p.parse_args();Path(args.receipt).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
