"""W30/31 conditional material vertex, support cost and independent source budgets.
Thermal equilibrium at fixed temperature and chemical potential, not a measured material.
"""
import numpy as np
import sympy as s
from scipy.special import expit
from pathlib import Path
import hashlib
import argparse

G=6.67430e-11
C=299792458.
G0=9.80665
RE=6371000.


def thermal(H,A,B,T=.6,mu=0.):
    """Second derivative of free fermion grand potential for H(q)=H+q A+q² B/2."""
    e,U=np.linalg.eigh(H);f=expit((mu-e)/T)
    v=U.conj().T@A@U;w=U.conj().T@B@U
    gap=e[None,:]-e[:,None];occ=f[:,None]-f[None,:]
    chi=np.empty_like(gap);near=abs(gap)<1e-9
    np.divide(occ,gap,out=chi,where=~near)
    chi[near]=((f*(1-f))[:,None]+(f*(1-f))[None,:])[near]/(2*T)
    response=float(np.sum(chi*abs(v)**2));direct=float(np.dot(f,w.diagonal().real))
    assert response>=-1e-12
    return direct,response,direct-response


def grand(H,T=.6,mu=0.):
    return -T*np.logaddexp(0,(mu-np.linalg.eigvalsh(H))/T).sum()


def compare(H,A,B):
    d,chi,h=thermal(H,A,B);step=2e-4
    fd=(grand(H+step*A+step**2*B/2)-2*grand(H)+grand(H-step*A+step**2*B/2))/step**2
    np.testing.assert_allclose(h,fd,atol=3e-6,rtol=3e-6)
    return d,chi,h


def fixture(H,A):
    # Same zero-field Hamiltonian AND first derivative; independent curvature port.
    I=np.eye(len(H));vals=[compare(H,A,b*I) for b in (-2.,0.,3.)]
    assert vals[1][2]<=0 and vals[2][0]>0 and vals[0][0]<0
    np.testing.assert_allclose([v[1] for v in vals],vals[0][1])
    np.testing.assert_allclose(vals[2][2]-vals[0][2],5*expit(-np.linalg.eigvalsh(H)/.6).sum())
    return vals


def original():
    p=Path(__file__).with_name('check_oct369_p018_periodic_tunnel_stress.py');b=p.read_bytes()
    if hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()!='f87d3177861f4c61f924d5ed6d137870a13abb4a':raise ValueError('OCT owner changed')
    import check_oct369_p018_periodic_tunnel_stress as m
    original_rows(m)


def original_rows(m):
    for k in (np.array([.4,-.7,1.3]),np.array([.6,.8,-.2])):
        for d in (-1,1):
            H=m.hsingle(k,d);A=(m.hsingle(k,d,exchange=1.)-m.hsingle(k,d,exchange=0.))
            print('OCT fixture',k.tolist(),d,fixture(H,A),flush=True)


def exact():
    q,x,K,l,J=s.symbols('q x K l J',real=True,nonzero=True)
    V=(K*x*x+l*l*x*x*q*q)/2-J*x
    xs=J/(K+l*l*q*q);W=s.factor(V.subs(x,xs))
    assert s.factor(s.diff(W,q,2)-l*l*xs*xs*(K-3*l*l*q*q)/(K+l*l*q*q))==0
    H=s.hessian(V,(q,x));schur=H[0,0]-H[0,1]**2/H[1,1]
    assert s.factor(s.diff(W,q,2)-schur.subs(x,xs))==0
    # Source stiffness threshold for positive relaxed mass, not bare curvature alone.
    assert s.factor(H[0,0]-schur-4*l**4*x*x*q*q/(K+l*l*q*q))==0
    # Quadratic fluctuation energy is not delivered work on an incident background.
    a,b=s.symbols('a b',real=True)
    assert s.expand((a+b)**2-a*a-b*b-2*a*b)==0
    print('PASS exact relaxed material Hessian, support cost and background cross term')


def physical():
    # W29 sampled conditional source; dimensionless q=canonical phi/M4.
    m=1.299843977920828;X=2.8460498941515415;ell=1e7;b=1.;a=.5
    alpha=.3004635489;target=.8*alpha/(1+alpha);delta=.8*alpha*G0
    pref=C**4/(8*np.pi*G);curvature=pref*(m*m-(b/ell)**2)/b**2
    # Per-cell conversion is illustrative only: no microscopic scale identified.
    cell_ev=curvature/(1e29*1.602176634e-19)
    volume=4*np.pi*(a*b)**3/3
    correction_energy=3*delta**2/(8*np.pi*G)*volume
    shell_volume=4*np.pi*(1-a**3)*b**3/3
    bare_earth_energy=3*(alpha*G0)**2/(8*np.pi*G)*volume
    print('conditional target',target,'X',X,'internal inverse length',m/b,'required direct curvature J/m3 per q^2',curvature,'illustrative eV/cell per q^2',cell_ev)
    print('massless cavity perturbation gradient energy J',correction_energy,'bare cavity energy J',bare_earth_energy,'shell volume m3',shell_volume)
    # A single model-dependent dimensionless coupling bound s=lambda^2/K.
    # For fixed max s, stored material energy density >= Delta curvature/(2s).
    # Here lambda is a physical potential-energy density coefficient's square root.
    for cap in (1e-3,1.,1e3):
        print('assumed lambda^2/K cap',cap,'material storage lower J',curvature*shell_volume/(2*cap))
    # Newton-normalization independent differential acceleration for same Earth source.
    for h in (1e3,4e5,2e6):
        t=np.exp(-h/ell)*(1+(RE+h)/ell)/(1+RE/ell)
        fractional=(1+alpha*t)/(1+alpha)-1
        print('altitude m',h,'fractional difference in r^2 g from surface calibration',fractional)
    # Long-wavelength plus-polarized plane GW, relative tidal acceleration amplitude.
    # Flux is not emitter input power; linear mean acceleration is zero.
    for hz in (1.,100.,1e6):
        w=2*np.pi*hz;L=1.;h=2*G0/(w*w*L)
        flux=C**3*w*w*h*h/(32*np.pi*G)
        np.testing.assert_allclose(flux,C**3*G0**2/(8*np.pi*G*w*w*L*L))
        print('plane GW 1g tide at 1m',hz,'Hz strain amplitude',h,'flux W/m2',flux,'weak strain',h<.01)
    # W30 scale is a necessary conditional vertex threshold, not an empirical exclusion.
    assert curvature>1e42 and correction_energy>0


def run():
    exact();rng=np.random.default_rng(30)
    for n in (2,6,12):
        for _ in range(4):
            H=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n));H=(H+H.conj().T)/2
            A=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n));A=(A+A.conj().T)/2
            fixture(H,A)
    # Exact degeneracy: divided-difference limit is required.
    fixture(np.eye(3),np.diag([1.,-1.,2.]))
    physical();print('PASS 13 thermal fixtures, independent curvature port, source-support threshold and SI budget')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--original',action='store_true');a=p.parse_args();run()
    if a.original:original()
