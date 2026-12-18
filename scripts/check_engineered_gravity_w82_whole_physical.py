#!/usr/bin/env python3
"""W41/W79 fixed-label material and 3D exterior source comparator, SI.
Not a calibrated apparatus, dynamical gravity solution or experimental replay.
"""
import json, math, argparse
from pathlib import Path
import numpy as np
import sympy as s
from numpy.polynomial.legendre import leggauss
G=6.67430e-11; c=299792458.; g=9.80665; mu0=4*math.pi*1e-7
ri=.04; ro=.1375; thick=.01; area=math.pi*(ro**2-ri**2); volume=area*thick

def exact():
    A,J,V,K,M,gamma,q=s.symbols('A J V K M gamma q',positive=True)
    e=M*A+J*V*A**4+K*A**2
    ee=e.subs(A,s.exp(-gamma*q))
    assert s.simplify(s.diff(ee,q)+gamma*(M*A+4*J*V*A**4+2*K*A**2).subs(A,s.exp(-gamma*q)))==0
    # fixed-label directional strain derivative of J |F^-T d|².
    x,y,z,u,v,w=s.symbols('x y z u v w',positive=True)
    W=x*y*z*(u*u/x**2+v*v/y**2+w*w/z**2)
    assert s.simplify(x*s.diff(W,x)+y*s.diff(W,y)+z*s.diff(W,z)-W)==0
    # tensor plus universal scalar source, static massless limit
    rho,S=s.symbols('rho S',real=True)
    assert s.expand(rho+S+(rho-S)/3-(4*rho+2*S)/3)==0
    # exact annular axial integral: integrate z' of z-distance/r³ over annulus
    R,a,b,Z=s.symbols('R a b Z',positive=True)
    f=lambda R:s.sqrt((Z-a)**2+R**2)-s.sqrt((Z-b)**2+R**2)
    assert s.simplify(s.diff(f(R),Z)-((Z-a)/s.sqrt((Z-a)**2+R**2)-(Z-b)/s.sqrt((Z-b)**2+R**2)))==0
    # harmonic passive pole power balance for one mode.
    k,m,d,omega=s.symbols('k m d omega',positive=True)
    H=1/(k-m*omega**2+s.I*d*omega)
    assert s.simplify(s.re(s.conjugate(s.I*omega*H))/2-d*omega**2*H*s.conjugate(H)/2)==0

def quadrature(lo,hi,n):
    x,w=leggauss(n); return (hi+lo)/2+(hi-lo)/2*x,(hi-lo)/2*w

def source(a,b,n):
    r,wr=quadrature(ri,ro,n); z,wz=quadrature(a,b,max(4,n//2)); phi=np.arange(4*n)*2*math.pi/(4*n)
    rr,zz,pp=np.meshgrid(r,z,phi,indexing='ij'); weights=np.broadcast_to((r*wr)[:,None,None]*wz[None,:,None]*2*math.pi/(4*n),rr.shape).ravel()
    p=np.stack([rr*np.cos(pp),rr*np.sin(pp),zz],axis=-1).reshape(-1,3)
    weights/=area*(b-a); assert abs(sum(weights)-1)<1e-10
    return p,weights

def response(src,point,mu=0.):
    p,w=src; d=np.asarray(point)-p; R=np.linalg.norm(d,axis=1); Y=np.exp(-mu*R)
    pot=-G/c**2*np.sum(w*Y/R)
    acc=-G/c**2*np.sum((w*Y*(1+mu*R)/R**3)[:,None]*d,axis=0)
    return np.r_[pot,acc]

def harmonic_gradient(src,point,frequency,mu):
    p,w=src; d=np.asarray(point)-p; R=np.linalg.norm(d,axis=1)
    k=np.sqrt(complex((2*math.pi*frequency/c)**2-mu**2))
    return -G/c**2*np.sum((w*np.exp(1j*k*R)*(1-1j*k*R)/R**3)[:,None]*d,axis=0)

def axis_acc(a,b,z):
    # positive z outside entire annulus, inward acceleration per joule.
    # stable numerical integral rather than cancellation of square roots.
    r,wr=quadrature(ri,ro,40); zz,wz=quadrature(a,b,12)
    d=z-zz[None,:]; K=d/(r[:,None]**2+d*d)**1.5
    return -G/c**2*2*math.pi*np.sum((r*wr)[:,None]*wz[None,:]*K)/(area*(b-a))

def main():
    exact(); layers=[(-.005,-.0015),(-.0015,.005)] # 6.5 mm upper, midpoint of reported 6–7 mm
    points=[(0,0,.025),(0,0,.1),(0,0,1),(0,0,3),(0,0,-3),(.1375,0,.1),(.1575,0,.1)]
    rows=[]
    coarse_src=[source(a,b,20) for a,b in layers]; fine_src=[source(a,b,40) for a,b in layers]
    for pt in points:
        coarse=np.array([response(src,pt) for src in coarse_src]); fine=np.array([response(src,pt) for src in fine_src]);
        err=np.max(abs(coarse-fine)); assert err<1e-28
        if pt[0]==0 and pt[2]>0:
            for (a,b),v in zip(layers,fine):assert abs(v[3]-axis_acc(a,b,pt[2]))<1e-30
        even=(fine[0]+fine[1])/2; odd=(fine[1]-fine[0])/2 # TV=1 J either case
        rows.append(dict(point_m=pt,even_per_J=even.tolist(),odd_per_J=odd.tolist(),quadrature_abs_difference=float(err)))
    # Same spatial source: finite-range and retarded scalar transfer only.
    spectral=[]
    for mu in (0.,.2/ro):
        for freq in (0.,3.8e6,7.6e6):
            z=3.; v=np.array([harmonic_gradient(src,(0,0,z),freq,mu)[2] for src in fine_src]); even=v.mean(); odd=(v[1]-v[0])/2
            if freq==0:
                assert abs(even-np.mean([response(src,(0,0,z),mu)[3] for src in fine_src]))<1e-38
            spectral.append(dict(mu_per_m=mu,frequency_Hz=freq,even=[float(even.real),float(even.imag)],odd=[float(odd.real),float(odd.imag)]))
    # exact geometric support bound for disk including thickness.
    R=math.hypot(ro,thick/2); d=3-R
    target=.005*g; tv=target*c*c*d*d/G
    # Universal conformal weak static source; |rho+S| <=4rho and |rho-S|<=4rho.
    # Both massless combined and massive with monotone Yukawa force factor <=1.
    massless_gain=10/3; massive_gain=16/3
    # 8.15 kOe thermodynamic critical field (0.815 T) independent sample, not apparatus calibration.
    uc=.815**2/(2*mu0); Econd=uc*volume; Emag=2**2/(2*mu0)*volume
    # Illustrative fully dense material 6300 kg/m³; not a measured rotor mass.
    mass=6300*volume; inertia=mass*(ro**2+ri**2)/2; rot=.5*inertia*(5000*2*math.pi/60)**2
    # For fixed mass transport with |displacement|<=delta, Newton Hessian norm 2/d^3.
    displacement=.001; transport=2*G*mass*displacement/d**3
    # Scalar positive perturbation gradient energy if uniform receiver over full annular projection.
    # This is not switching work; background interference can change total energy.
    V=area*3; grad=target/(c*c/math.sqrt(6)); field=c**4*grad*grad*V/(16*math.pi*G)
    far=rows[3]; even=abs(far['even_per_J'][3]); odd=abs(far['odd_per_J'][3]);
    # Drive energy at resonance cannot grow beyond energy injected in passive zero-initial system.
    # No quantitative physical pole or damping inferred from W81.
    out=dict(geometry=dict(inner_m=ri,outer_m=ro,thickness_m=thick,upper_thickness_m=.0065,volume_m3=volume,ball_radius_m=R),receivers=rows,scalar_spectral=spectral,
        target_m_s2=target,source_tv_min_J=tv,complete_positive_energy_min_massless_J=tv/massless_gain,complete_positive_energy_min_massive_J=tv/massive_gain,
        even_required_tv_J=target/even,odd_required_tv_J=target/odd,condensation_comparator_J=Econd,magnetic_2T_disk_volume_comparator_J=Emag,illustrative_rotor_mass_kg=mass,illustrative_rotation_J=rot,
        effective_condensation_gain_needed=tv/Econd,unit_gain_condensation_accel_bound_m_s2=G*Econd/(c*c*d*d),mass_transport_1mm_bound_m_s2=transport,
        scalar_gradient_perturbation_energy_J=field,clock_target_fraction=target*3/c**2,raw_experiment_replay=False,physical_calibration=False)
    assert abs(rows[3]['even_per_J'][3]/rows[2]['even_per_J'][3])<.12
    assert abs(rows[3]['odd_per_J'][3])<abs(rows[3]['even_per_J'][3])*.01
    p=argparse.ArgumentParser();p.add_argument('--receipt',required=True);a=p.parse_args();Path(a.receipt).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({k:v for k,v in out.items() if k!='receivers'},indent=2))
if __name__=='__main__':main()
