"""Signed coefficient cube and actual unbiased constitutive parity audit.

Formal amplitude degree, signed harmonic index and spatial observation
are separate axes; not a physical dimension count or a calibrated
conversion operator. No operational parameter selection.
"""
from itertools import product
from copy import deepcopy
import sympy as S
import numpy as np
from solar_earth_three_two_phase_geometry import mean_product

def monomials(max_degree):
    if type(max_degree)!=int or max_degree<0:raise ValueError('degree')
    for d in range(max_degree+1):
        for a in range(d+1):
            for A in range(d-a+1):
                for b in range(d-a-A+1):
                    B=d-a-A-b
                    yield (a,A,b,B)

def harmonic(k):
    a,A,b,B=k
    return 2*(a-A)+3*(b-B)

def resonant_phase_terms(max_degree,parity):
    """Zero harmonic and nontrivial relative phase, in a formal
    polynomial in a,conj(a),b,conj(b). Homogeneous field reversal
    restricts scalar energy/work to even degree. Analytic expansion
    around unbiased zero fields needed for Taylor interpretation."""
    if parity not in (0,1):raise ValueError('parity')
    return [k for k in monomials(max_degree) if sum(k)%2==parity
            and harmonic(k)==0 and (k[0]!=k[1] or k[2]!=k[3])]

def cube(coeffs,P,degree_parity,target):
    """Three commuting projectors: degree parity, signed harmonic
    index and declared orthogonal spatial projection P. All eight
    residual sectors retained, reconstruct exactly. Inner product is
    formal coefficient-space Euclidean, not a physical energy metric.
    P must be independent of degree and harmonic on this chart."""
    P=S.Matrix(P);n=P.rows
    if P.cols!=n or P!=P.H or P*P!=P or degree_parity not in (0,1):
        raise ValueError('orthogonal indexed chart')
    I=S.eye(n);sectors={bits:{} for bits in product((0,1),repeat=3)}
    for k,v in coeffs.items():
        if len(k)!=4 or any(type(i)!=int or i<0 for i in k):raise ValueError('monomial index')
        v=S.Matrix(v)
        if v.shape!=(n,1):raise ValueError('coefficient fibre')
        i=int(sum(k)%2==degree_parity);j=int(harmonic(k)==target)
        sectors[i,j,1][k]=P*v;sectors[i,j,0][k]=(I-P)*v
        assert sum((sec.get(k,S.zeros(n,1)) for sec in sectors.values()),S.zeros(n,1))==v
        assert S.simplify((v.H*v)[0]-sum((sec.get(k,S.zeros(n,1)).H*sec.get(k,S.zeros(n,1)))[0] for sec in sectors.values()))==0
    return sectors

def face_residual(A,B,v):
    """Ordered operation defect, retained with both endpoints.
    General material operators need not commute with projection."""
    A,B,v=map(S.Matrix,(A,B,v))
    ab=A*B*v;ba=B*A*v
    return dict(first=ab,second=ba,residual=ab-ba)

def event_identity():
    """Original solar_population_event formula on a scalar component.
    Hold population/removal/creation fixed. Birth velocity is zero.
    Positive old/new population chart. At zero support use original
    padded zero slot convention rather than divide by zero."""
    z,n,r,c,V,m=S.symbols('z n r c V m',real=True)
    remain=n-r;new=remain+c
    out=remain*z/S.sqrt(n*new)
    removed=r*z*z/(2*n)
    mix=remain*c*z*z/(2*n*new)
    assert S.simplify(out.subs(z,-z)+out)==0
    assert S.simplify((removed+mix).subs(z,-z)-removed-mix)==0
    assert S.simplify((out*out-z*z)/2+removed+mix)==0
    return out,removed+mix

def midpoint_identity():
    """Same algebraic midpoint map as Planet.step, fixed material
    and homogeneous boundary drive. Matrix linearity extends scalar
    rational control to the actual finite generator."""
    x,a,A,C,h=S.symbols('x a A C h',real=True)
    mid=(x+h*C*a)/(1-h*A/2)
    y=2*mid-x;b=C*mid-a
    for u in (mid,y,b):assert S.simplify(u.subs({x:-x,a:-a},simultaneous=True)+u)==0
    assert S.simplify((mid**2).subs({x:-x,a:-a},simultaneous=True)-mid**2)==0

def sign_state(p):
    """Reverse perturbation fields, currents, all wave queues and
    driven charge. Background B, density and heat remain fixed.
    Not physical time reversal or reversal of the background B."""
    p=deepcopy(p)
    p.x=-p.x;p.z=[-v for v in p.z];p.down=-p.down;p.up=-p.up
    p.charge=-p.charge;p.magnetic_divergence=-p.magnetic_divergence
    return p

def parity_replay(planet,steps):
    """Actual native Planet.step two-route control. Same prescribed
    deposition, cooling, collision law and transport. Bias-free birth
    required. No analytic Taylor remainder or physical certification."""
    if np.any(planet.birth!=0):raise ValueError('unreversed birth bias')
    a=deepcopy(planet);b=sign_state(planet);rows=[]
    for k,s in enumerate(steps):
        if s.get('deposition') is None:raise ValueError('forward deposition chart')
        u=dict(s);u['outer']=-np.asarray(s['outer'])
        ra=a.step(**s);rb=b.step(**u)
        expected=sign_state(a).state();actual=b.state()
        errs=[float(np.linalg.norm(x-y)) for x,y in zip(expected,actual)]
        for x,y,e in zip(expected,actual,errs):
            if e>1e-9*max(np.linalg.norm(x),np.linalg.norm(y),1e-30):raise ValueError('field sign face residual')
        for key in ('incident_J','outgoing_J','tube_loss_J','ground_loss_J','collision_internal_J','controller_input_J','cooling_J','storage_delta_J'):
            if not np.isclose(ra[key],rb[key],rtol=1e-9,atol=1e-30):raise ValueError('work parity face residual')
        rows.append(dict(index=k,state_residuals=errs))
    return dict(rows=rows,physical_admission=False)

def fixture():
    event_identity();midpoint_identity()
    assert resonant_phase_terms(4,0)==[]
    assert resonant_phase_terms(9,0)==[]
    assert set(resonant_phase_terms(10,0))=={(6,0,0,4),(0,6,4,0)}
    assert set(resonant_phase_terms(5,1))=={(3,0,0,2),(0,3,2,0)}
    assert mean_product(3,2)!=0
    P=S.diag(1,0);v=S.Matrix([2,-3]);coeffs={(3,0,0,2):v,(6,0,0,4):v,(1,0,0,0):v}
    sectors=cube(coeffs,P,0,0)
    assert sectors[0,1,1][(3,0,0,2)]==S.Matrix([2,0])
    assert sectors[1,1,0][(6,0,0,4)]==S.Matrix([0,-3])
    assert face_residual(P,S.Matrix([[0,1],[1,0]]),v)['residual']==S.Matrix([-3,-2])
    print('PASS parity selection, exact eight-sector reconstruction and noncommuting face control',flush=True)

def native_fixture():
    from solar_earth_causal_planetary_mesh import fixture_planet
    p=fixture_planet(1.)
    p.mat['kinetics']['heater_ionization_per_J']=[.001,.001]
    z=np.zeros(len(p.tubes));a=z.copy();a[0]=1.
    steps=[dict(outer=a if k==0 else z,deposition=np.full(p.n,.1),
                cooling=np.zeros(p.n)) for k in range(4)]
    assert len(parity_replay(p,steps)['rows'])==4
    print('PASS actual native sign-reversed history and even work replay',flush=True)
if __name__=='__main__':fixture();native_fixture()
