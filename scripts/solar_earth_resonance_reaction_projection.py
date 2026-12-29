"""Exact local reaction projection on the existing signed harmonic carrier.

Original population_event.reaction at fixed pre-event state. Conditional
collision-work input from frozen linear midpoint; no self-consistent
periodic atmospheric trajectory, actuator, physical coefficient fit,
directional flux, or useful load inferred.
"""
import sympy as S
import numpy as np
from math import factorial
from solar_earth_resonance_hyperfabric import harmonic, cube
from solar_population_event import reaction

a,A,b,B=S.symbols('a A b B')
variables=(a,A,b,B)
target=(6,0,0,4)
conjugate_target=(0,6,4,0)

def exact(x):
    x=S.sympify(x)
    if x.has(S.Float):raise ValueError('exact coefficient required')
    return x

def gram_work(u,v,R):
    """Local normalized midpoint vectors u,v, conjugates retained.
    R is an integrated loss metric (dt times local collision form).
    Formal amplitudes multiply signed carriers. Real physical samples
    are obtained only after imposing A=conj(a), B=conj(b).
    """
    u,v,R=map(S.Matrix,(u,v,R))
    if u.cols!=1 or v.shape!=u.shape or R.shape!=(u.rows,u.rows) or R!=R.T or R.has(S.Float) or u.has(S.Float) or v.has(S.Float):
        raise ValueError('exact real loss metric and modal chart')
    if any(x.is_real is not True for x in R) or R.is_positive_semidefinite is not True:
        raise ValueError('nonnegative collision form')
    z=a*u+A*u.conjugate()+b*v+B*v.conjugate()
    return S.Poly(S.expand((z.T*R*z)[0]),*variables)

def projection(poly):
    poly=S.Poly(poly,*variables)
    selected={k:w for k,w in poly.terms() if harmonic(k)==0}
    rejected={k:w for k,w in poly.terms() if harmonic(k)!=0}
    return selected,rejected

def reaction_jet(Q,surviving_pool,activation,order=5):
    """Original birth = baseline_birth + pool_surv*(1-exp(-activation Q)).
    pool_surv = available neutral precursor times baseline survival,
    computed at fixed initial density, temperature, baseline deposition
    and removal. Q is the additional quadratic collision energy.
    Coefficients through amplitude degree 2*order. For a real sample with
    x=activation Q>=0, absolute scalar remainder <=pool_surv*x^(order+1)/(order+1)!.
    """
    N,g=map(exact,(surviving_pool,activation));Q=S.Poly(Q,*variables)
    if N.is_nonnegative is not True or g.is_nonnegative is not True or type(order)!=int or order<0:
        raise ValueError('reaction domain')
    if any(sum(k)!=2 for k,w in Q.terms() if w!=0):raise ValueError('quadratic input')
    return S.Poly(sum(((-1)**(j+1)*N*g**j*Q.as_expr()**j/S.factorial(j) for j in range(1,order+1)),S.S.Zero),*variables)

def leading(Q,surviving_pool,activation):
    """Direct fifth power of the quadratic loss form. All paths to
    a^6 B^4 must use only a^2, aB, B^2. Includes cross-mode collision
    Gram terms, not a postulated fifth-order Hamiltonian."""
    N,g=map(exact,(surviving_pool,activation))
    if N.is_nonnegative is not True or g.is_nonnegative is not True:raise ValueError('reaction domain')
    Q=S.Poly(Q,*variables)
    if any(sum(k)!=2 for k,w in Q.terms() if w!=0):raise ValueError('quadratic input')
    x=Q.coeff_monomial(a*a);y=Q.coeff_monomial(a*B);z=Q.coeff_monomial(B*B)
    k=S.expand(N*g**5*(10*x**3*z**2+30*x*x*y*y*z+5*x*y**4)/120)
    return k

def remainder(surviving_pool,x,order=5):
    N,x=map(exact,(surviving_pool,x))
    if N.is_nonnegative is not True or x.is_nonnegative is not True or type(order)!=int or order<0:
        raise ValueError('nonnegative sample')
    return N*x**(order+1)/factorial(order+1)

def time_faces(coeffs,count):
    """Uniform full-period discrete average projects harmonic mod N.
    Exact continuous average projects harmonic zero. Retain alias rows,
    not merely their potentially cancelling sum. Finite arbitrary
    observations require their actual time weights and phase reference."""
    if type(count)!=int or count<1:raise ValueError('sample count')
    continuous={k:w for k,w in coeffs.items() if harmonic(k)==0}
    alias={k:w for k,w in coeffs.items() if harmonic(k)!=0 and harmonic(k)%count==0}
    discrete={**continuous,**alias}
    residual={k:w for k,w in alias.items() if w!=0}
    return dict(continuous=continuous,discrete=discrete,alias=residual)

def fixture():
    Q=gram_work([1],[1],[[1]])
    J=reaction_jet(Q,1,1)
    k=leading(Q,1,1)
    assert k==S.Rational(7,4) and J.coeff_monomial(a**6*B**4)==k
    assert J.coeff_monomial(A**6*b**4)==k
    sel,rem=projection(J)
    phase={i:w for i,w in sel.items() if i[0]!=i[1] or i[2]!=i[3]}
    assert phase=={target:k,conjugate_target:k}
    # Orthogonal spatial Gram channels do not in general kill the
    # saturation cross-term; absent one carrier does.
    Q2=gram_work([1,0],[0,1],S.eye(2))
    assert leading(Q2,1,1)==S.Rational(1,12)
    assert leading(gram_work([1],[0],[[1]]),1,1)==0
    assert leading(Q,0,1)==0 and leading(Q,1,0)==0
    # Opposite local coefficients can cancel in the selected spatial
    # observation while the complementary fibre remains populated.
    Q3=gram_work([1],[S.I],[[1]])
    assert leading(Q3,1,1)==k # fourth power of conjugate phase i
    Q4=gram_work([1],[(1+S.I)/S.sqrt(2)],[[1]])
    assert S.simplify(leading(Q4,1,1)+k)==0
    P=S.ones(2)/2;v=S.Matrix([k,-k])
    sectors=cube({target:v},P,0,0)
    assert sectors[1,1,1][target]==S.zeros(2,1)
    assert sectors[1,1,0][target]==v
    # Degree <=10 implies |harmonic|<=30. A complete uniform
    # 31-point grid introduces no alias at this truncation only.
    co=dict(J.terms())
    assert time_faces(co,31)['alias']=={}
    assert time_faces(co,5)['alias']
    assert remainder(1,S.Rational(1,10))==S.Rational(1,720000000)
    print('PASS original reaction coefficient, spatial residual and full-period alias controls',flush=True)

def donor_fixture():
    """Independent original reaction replay at exact-rational ingress
    samples, not extraction of a tiny coefficient by subtraction."""
    q=dict(recombination_m3_s=[0.,0.],ionization_s_inv=[0.,0.],
           heater_ionization_per_J=[1.,0.])
    n=np.array([2.,1.,1.]);pool=np.array([1.,1.])
    Q=gram_work([1],[1],[[1]]);J=reaction_jet(Q,1,1)
    for i in range(5):
        t=S.Rational(i,100)
        sub={a:t,A:t,b:t,B:t}
        w=Q.as_expr().subs(sub)
        y=J.as_expr().subs(sub)
        r,c,p=reaction(n,pool,1.,float(w),1.,q)
        err=abs(c[1]-float(y))
        assert err<=float(remainder(1,w))+1e-14
        assert c[0]==c[1] and c[2]==0 and abs(p[0]+c[1]-1)<1e-14
    print('PASS original reaction replay against exact polynomial remainder',flush=True)
if __name__=='__main__':fixture();donor_fixture()
