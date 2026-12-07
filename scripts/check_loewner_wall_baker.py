"""JMD/DASHI algebraic-to-algebraic stationary chart exceptional locus.
Baker supplies necessity; polynomial arithmetic supplies finite candidates.
No exclusion of transcendental physical inverses from an empty locus.
"""
from math import lcm
from functools import reduce
import sympy as S
from sympy.polys.numberfields import to_number_field


def irrational_rows(factors):
    gs=[S.sympify(g) for p,g in factors]
    if all(g.is_Rational for g in gs):return []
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
    return out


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


def main():
    q=S.Rational;r=S.Symbol('r',real=True);z=S.Symbol('z');I=S.I
    k=S.sqrt(2)/10;p=(1+I*S.sqrt(3))/2
    f=[(S.S.One,q(1,2)+k),(-S.S.One,q(1,2)+k),(p,q(1,4)-k),(S.conjugate(p),q(3,4)-k)]
    assert all(g>0 for _,g in f) and S.simplify(sum(g for _,g in f)-2)==0
    P=wall_polynomial(f,S.S.One,r);assert P.monic().as_expr()==r*r-r/2
    assert P.real_roots()==[0,q(1,2)]
    x=q(1,2);A=[S.simplify(1-x/p) for p,g in f]
    assert S.simplify(A[0]*A[1]-A[2]*A[3])==0
    # All A in the open right half-plane. Here each conjugate pair
    # has real positive product; the irrational part cancels as LOGS.
    assert A[0]>0 and A[1]>0 and A[3]==S.conjugate(A[2])
    assert S.simplify(A[2]/A[3]-(1+I*S.sqrt(3))/2)==0
    # Principal arguments: p=+60 deg gives A2=3/4+i sqrt(3)/4.
    assert S.im(A[2])>0
    # Correct ratio is exp(i*pi/3); explicit algebraic target exp(i*pi/12)*2/3.
    w=(S.sqrt(6)+S.sqrt(2)+I*(S.sqrt(6)-S.sqrt(2)))/6
    rational_part=[q(1,2),q(1,2),q(1,4),q(3,4)]
    assert S.simplify(w**4*S.prod(a**int(4*g) for a,g in zip(A,rational_part))-x**4)==0
    assert S.re(w)>0 and S.im(w)>0
    # Source is actual positive Herglotz reciprocal: normalized logarithmic derivative.
    F=1+sum(g*z/(p-z) for p,g in f)
    assert S.simplify(F.subs(z,0)-1)==0
    assert S.simplify(S.im(S.diff(F,z).subs(z,0)))!=0 # noninvariant real ray
    # Two distinct factors with irrational residues: only z=0 is possible.
    two=[(S.S.One,1+k),(I,1-k)]
    P=exceptional_polynomial(two,z);assert P.degree()==1 and P.eval(0)==0
    assert exceptional_polynomial([(S.S.One,S.Integer(2))],z) is None
    assert exceptional_polynomial(f,z,max_degree=1) is None
    print('PASS noninvariant four-factor irrational wall witness at r=1/2; two-factor algebraicity obstruction; rational/degree admission')
if __name__=='__main__':main()
