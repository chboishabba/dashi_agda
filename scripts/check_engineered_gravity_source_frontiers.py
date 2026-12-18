"""Source-owned conditional Earth/radion, reciprocal-shell and localized GR frontiers.
No empirical parameter admission or massive-shell transfer assumed.
"""
import math
import sympy as s
from scipy.optimize import brentq

G=6.67430e-11
C=299792458.
G0=9.80665
RE=6371000.


def earth_factor(z):
    # Uniform sphere, r=R; relative to the massless scalar acceleration.
    if z<0:raise ValueError('negative mass')
    if z<1e-3:
        return 1-2*z*z/5+z**3/3-6*z**4/35
    return 3*(1+z)*((z-1)+(z+1)*math.exp(-2*z))/(2*z**3)


def range_for_shield(q,alpha=1/3):
    # Ideal removal of scalar component ONLY, not actual massive shell.
    if not 0<q<alpha/(1+alpha):raise ValueError('no finite positive range for target')
    z=brentq(lambda z:alpha*earth_factor(z)/(1+alpha*earth_factor(z))-q,1e-8,1e8)
    return RE/z


def shell(q,alpha=1/3,f=1/8):
    # Actual massless two-channel reciprocal shell; q is total fractional reduction.
    if not 0<f<1 or not 0<q<alpha/(1+alpha):raise ValueError('outside finite massless passive shell image')
    tau=1-q*(1+alpha)/alpha
    c2=9*(1/tau-1)/(2*(1-f))
    # Stable expression for lambda_min of determinant-one kinetic block.
    margin=2/(2+c2+math.sqrt(c2*(c2+4)))
    dipole=math.sqrt((1-f)*tau*(1-tau)/2)
    return tau,math.sqrt(c2),margin,dipole


def exact():
    z,r,R,m,S,a,mu,f,c,tau=s.symbols('z r R m S a mu f c tau',positive=True)
    H=3*(1+z)*((z-1)+(z+1)*s.exp(-2*z))/(2*z**3)
    assert s.limit(H,z,0)==1 and s.limit(z*H,z,s.oo)==s.Rational(3,2)
    assert s.series(H,z,0,5).removeO()==1-2*z*z/5+z**3/3-6*z**4/35
    # Original spherical Helmholtz matched solution and receiver derivative.
    outside=S*(R*m*s.cosh(R*m)-s.sinh(R*m))*s.exp(-m*r)/(m**3*r)
    relative=s.simplify((-s.diff(outside,r)).subs(r,R)/(S*R/3)).subs(m,z/R)
    assert s.simplify(s.expand(relative.rewrite(s.exp)-H))==0
    # Reciprocal shell owner; coefficient sign remains in exterior cross dipole.
    M=s.Matrix([[1,-c],[-c,1+c*c]])
    assert M.det()==1
    assert s.factor((M-mu*s.eye(2)).det()-(1-mu)**2+mu*c*c)==0
    t=9/(9+2*(1-f)*c*c);d=(1-f)*c*t/3
    assert s.factor(d*d-(1-f)*t*(1-t)/2)==0
    assert s.factor(t.subs(c,(1-mu)/s.sqrt(mu))-9/(9+2*(1-f)*(1-mu)**2/mu))==0
    # Local active stress scale for a pure de Sitter vacuum ball, not an exterior shell solution.
    lam,k=s.symbols('Lambda k',positive=True)
    assert s.simplify((lam*k**4/(8*s.pi*a)*4*s.pi*R**3/3).subs(lam,3*z/(k*k*R))-k*k*z*R**2/(2*a))==0
    # Canonical Einstein-frame dimensionless scalar: u=c^4|grad phi|^2/(16pi G).
    beta,v=s.symbols('beta v',positive=True)
    assert s.simplify((k**4*v*v/(16*s.pi*a)).subs(v,z/(k*k*beta))-z*z/(16*s.pi*a*beta**2))==0
    print('PASS exact sphere matching readout, asymptotics, reciprocal margin and dipole, vacuum/scalar energy scales')


def compactification():
    # Literal finite-sum Casimir formulas from the master one-loop donor;
    # evaluate only its three stated spectra, not a physical spectrum fit.
    from mpmath import mp
    with mp.workdps(55):
        Z=mp.zeta(5);C0=3*Z/(64*mp.pi**6)
        HC=mp.mpf('0.1973269804e-15');MP=mp.mpf('2.435e18')
        def F(z,deriv=0):
            if deriv==0:return mp.fsum(mp.exp(-n*z)*(1+n*z+(n*z)**2/3)/n**5 for n in range(1,129))/Z
            if deriv==1:return -z/(3*Z)*mp.fsum(mp.exp(-n*z)*(1+n*z)/n**3 for n in range(1,129))
            if deriv==2:return -1/(3*Z)*mp.fsum(mp.exp(-n*z)*(1+n*z-(n*z)**2)/n**3 for n in range(1,129))
            raise ValueError('derivative')
        for a,d in ((9,12),(4,8),(1,4)):
            z=mp.findroot(lambda t:F(t)-t*F(t,1)/5-mp.mpf(a)/d,(1,7))
            U2=d*(z*z*F(z,2)-4*z*F(z,1));assert U2>0
            p=mp.sqrt(mp.mpf(2)/3*C0*U2)
            for q in (.1,.2):
                length=mp.mpf(range_for_shield(q))
                rad=mp.sqrt(length*HC*p/MP)
                gkk=mp.sqrt(2)*HC/(MP*rad)
                print('spectrum',a,d,'target',q,'radius_m',float(rad),'geometric_gauge_coupling',float(gkk),'radion_prefactor',float(p))
            short=MP*mp.mpf('1e-24')**2/(HC*p)
            print('spectrum',a,d,'range_at_1e-24_m',float(short),'ideal_earth_fraction',earth_factor(RE/float(short))/(3+earth_factor(RE/float(short))))


def run():
    exact()
    for q in (.01,.1,.2,.24):
        print('fraction',q,'ideal_scalar_removal_min_range_m',range_for_shield(q),'massless_tau_c_margin_dipole',shell(q),flush=True)
    for margin in (.1,.01,.001):
        tau=9/(9+2*(1-1/8)*(1-margin)**2/margin)
        print('kinetic_margin',margin,'max_massless_total_attenuation',(1-tau)/4)
    for L in (1.,1e3,1e6,RE,1e8):
        a=earth_factor(RE/L)/3
        print('range_m',L,'scalar_tensor_ratio',a,'ideal_removal_fraction',a/(1+a))
    # Pure scalar gradient, canonical beta^2=1/6, independent zero background.
    density=3*G0**2/(8*math.pi*G)
    # de Sitter interior proper acceleration equals weak-field g at 1m to leading order.
    print('1g canonical scalar gradient energy J/m3',density)
    print('1g at 1m vacuum interior energy J',C*C*G0/(2*G))
    print('1g scalar component at 1m ordinary trace massless source kg',3*G0/G)
    assert all(earth_factor(z)>earth_factor(2*z)>0 for z in (.01,.1,1,10,100,1e6))
    for fn in (range_for_shield,shell):
        try:fn(.25)
        except ValueError:pass
        else:raise AssertionError('finite 25% target admitted')
    compactification()
    print('PASS numerical reverse thresholds and passive ceiling refusal; no physical parameter admission')

if __name__=='__main__':run()
