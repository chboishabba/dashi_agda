"""JMD/DASHI algebraic-to-algebraic stationary chart exceptional locus.
Baker supplies necessity; exact branch lifts supply sufficiency.
No exclusion of transcendental physical inverses from an empty locus.
"""
from math import lcm
import sympy as S
from sympy.polys.numberfields import to_number_field
from check_loewner_log_winding import lifted_product


def exponent_coordinates(factors):
    gs=[S.sympify(g) for p,g in factors]
    if all(g.is_Rational for g in gs):return gs,[]
    theta=to_number_field(gs);d=theta.minpoly.degree()
    rows=[]
    for g in gs:
        a=list(map(S.Rational,to_number_field(g,theta).native_coeffs()))
        rows.append([S.S.Zero]*(d-len(a))+a)
    out=[]
    for k in range(d-1): # omit the rational coordinate, i.e. constant term
        v=[a[k] for a in rows]
        if not any(v):continue
        den=lcm(*(int(a.q) for a in v));v=[int(a*den) for a in v]
        g=S.gcd_list(v);v=[int(a//g) for a in v]
        assert sum(v)==0 # original sum of exponents = 2
        out.append(v)
    assert out
    return [a[-1] for a in rows],out


def irrational_rows(factors):
    return exponent_coordinates(factors)[1]


def exceptional_polynomial(factors,z,max_degree=64):
    """Necessary complex polynomial for nonzero algebraic z with algebraic h(z).
    None means the irrational-coefficient/degree route is not admitted.
    All factors are assumed to be validated distinct unit sites, positive exponents.
    """
    rows=irrational_rows(factors)
    polys=[]
    for v in rows:
        degree=sum(max(k,0) for k in v)
        if degree>max_degree:continue
        A=[1-z/p for p,g in factors]
        f=S.prod(a**k for a,k in zip(A,v) if k>0)-S.prod(a**(-k) for a,k in zip(A,v) if k<0)
        P=S.Poly(S.expand(f),z,extension=True)
        assert not P.is_zero # distinct linear factors, nonzero row
        polys.append(P)
    if not polys:return None
    # One polynomial suffices; taking the smallest is a safe cost reduction.
    return min(polys,key=lambda p:p.degree())


def wall_polynomial(factors,eta,r,max_degree=64):
    z=S.Dummy('z');P=exceptional_polynomial(factors,z,max_degree)
    if P is None:return None
    p=S.Poly(S.expand(P.as_expr().subs(z,eta*r)),r)
    real=S.Poly(sum(S.simplify(S.re(c))*r**m[0] for m,c in p.terms()),r,extension=True)
    imag=S.Poly(sum(S.simplify(S.im(c))*r**m[0] for m,c in p.terms()),r,extension=True)
    # Both components must vanish. Taking the smaller nonzero one is necessary.
    return min((x for x in (real,imag) if not x.is_zero),key=lambda p:p.degree())


def algebraic_image(factors,z,simplify,sign):
    """Exact image on admitted algebraic disk points and validated factors.
    None means provably nonalgebraic, not a numerical failure. The sign
    oracle may separately refuse. Every irrational coordinate must have
    product one AND zero integer winding, not merely the former.
    """
    z=simplify(S.sympify(z))
    if sign(simplify(z*S.conjugate(z)))==0:return S.S.Zero
    if sign(simplify(1-z*S.conjugate(z)))<=0:raise ValueError('open disk required')
    rational,rows=exponent_coordinates(factors)
    A=[simplify(1-z/p) for p,g in factors]
    for row in rows:
        P,k=lifted_product([(m,a) for m,a in zip(row,A) if m],simplify,sign)
        if k or sign(simplify(S.re(P)-1)) or sign(simplify(S.im(P))):return None
    return simplify(z*S.prod(a**(-q) for a,q in zip(A,rational)))


def algebraic_ray_images(factors,eta,max_degree=64):
    """Enumerate all nonzero algebraic-to-algebraic points on an algebraic ray.
    Uses the original exact real root and embedding backend. An unadmitted
    polynomial budget is an Unknown, not an empty locus. Rational-exponent
    charts are outside this finite exceptional enumeration API.
    """
    from check_loewner_algebraic_phase import Unknown,simp,sg,unit,real_poly_roots,zero
    eta=unit(eta);r=S.Symbol('r',real=True)
    P=wall_polynomial(factors,eta,r,max_degree)
    if P is None:raise Unknown('finite irrational locus not admitted')
    out=[]
    for t in real_poly_roots(P):
        if sg(t)<=0 or sg(1-t)<=0 or any(zero(t-u) for u,_ in out):continue
        w=algebraic_image(factors,simp(t*eta),simp,sg)
        if w is not None:out.append((t,w))
    return out


def main():
    q=S.Rational;r=S.Symbol('r',real=True);z=S.Symbol('z');I=S.I
    def sign(x):
        if x.is_zero:return 0
        if x.is_positive:return 1
        if x.is_negative:return -1
        raise ValueError('fixture sign not established')
    simp=S.simplify
    k=S.sqrt(2)/10;p=(1+I*S.sqrt(3))/2
    f=[(S.S.One,q(1,2)+k),(-S.S.One,q(1,2)+k),(p,q(1,4)-k),(S.conjugate(p),q(3,4)-k)]
    assert all(g>0 for _,g in f) and simp(sum(g for _,g in f)-2)==0
    P=wall_polynomial(f,S.S.One,r);assert P.monic().as_expr()==r*r-r/2
    assert P.real_roots()==[0,q(1,2)]
    x=q(1,2);A=[simp(1-x/p) for p,g in f]
    assert simp(A[0]*A[1]-A[2]*A[3])==0
    assert A[0]>0 and A[1]>0 and A[3]==S.conjugate(A[2])
    assert simp(A[2]/A[3]-(1+I*S.sqrt(3))/2)==0
    assert S.im(A[2])>0
    w=(S.sqrt(6)+S.sqrt(2)+I*(S.sqrt(6)-S.sqrt(2)))/6
    rational_part=[q(1,2),q(1,2),q(1,4),q(3,4)]
    assert simp(w**4*S.prod(a**int(4*g) for a,g in zip(A,rational_part))-x**4)==0
    assert S.re(w)>0 and S.im(w)>0
    F=1+sum(g*z/(p-z) for p,g in f)
    assert simp(F.subs(z,0)-1)==0
    assert simp(S.im(S.diff(F,z).subs(z,0)))!=0
    two=[(S.S.One,1+k),(I,1-k)]
    P=exceptional_polynomial(two,z);assert P.degree()==1 and P.eval(0)==0
    assert exceptional_polynomial([(S.S.One,S.Integer(2))],z) is None
    assert exceptional_polynomial(f,z,max_degree=1) is None
    # Sufficiency: the returned rational-power expression has the exact
    # chart value, independently of a supplied chart target.
    image=algebraic_image(f,x,simp,sign)
    assert image is not None
    assert simp(S.expand_complex(image-w))==0
    assert algebraic_image(f,q(1,4),simp,sign) is None
    assert algebraic_image(two,x,simp,sign) is None
    assert algebraic_image(two,S.S.Zero,simp,sign)==0
    assert algebraic_image([(S.S.One,S.Integer(2))],x,simp,sign)==2
    # Two conjugate pairs of positive-real-part factors with nonzero
    # winding at product equality. Realize them at radius 1/2 by
    # intersecting the factor argument rays with |1-A|=1/2.
    a=(S.sqrt(3)+I)/2;b=(S.sqrt(6)+S.sqrt(2)+I*(S.sqrt(6)-S.sqrt(2)))/4
    t=lambda u:S.re(u)-S.sqrt(q(1,4)-S.im(u)**2)
    for u in (a,b):
        assert simp((1-t(u)*u)*(1-t(u)*S.conjugate(u))-q(1,4))==0
        assert t(u).is_positive
    assert simp((a/S.conjugate(a))**5*(b/S.conjugate(b))**2-1)==0
    product,winding=lifted_product([(5,a),(-5,S.conjugate(a)),(2,b),(-2,S.conjugate(b))],simp,sign)
    assert simp(product-1)==0 and winding==1
    print('PASS original exceptional locus; 5 exact algebraic-image controls; realizable right-half-plane winding countercontrol')
if __name__=='__main__':main()
