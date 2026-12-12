"""Rational Taylor/reciprocal enclosure primitives for harmonic slabs.
Polynomial plus uniform scalar error, on s in [0,1].
No floating coefficients or sampled extrema are accepted.
"""
import sympy as S
from functools import lru_cache
from solar_steelman_history_polynomial_defect import bernstein_bound

s=S.Symbol('s',real=True)
SQRT2_LO=S.Rational(1414213562373095048801688724209,10**30)
SQRT2_HI=SQRT2_LO+S.Rational(1,10**30)
assert SQRT2_LO**2<2<SQRT2_HI**2

def rational_quadratic(p):
    # Enclose exact Q(sqrt(2))[s] coefficients by a rational polynomial
    # and a uniform error on s in [0,1]. No floating conversion.
    q=S.S.Zero;err=S.S.Zero
    mid=(SQRT2_LO+SQRT2_HI)/2
    for (k,),coeff in S.Poly(p,s,extension=S.sqrt(2)).terms():
        v=S.expand(S.radsimp(coeff))
        b=S.expand(v).coeff(S.sqrt(2))
        a=S.simplify(v-b*S.sqrt(2))
        if not (a.is_Rational and b.is_Rational):
            raise TypeError('coefficient outside Q(sqrt(2))')
        q+=(a+b*mid)*s**k
        err+=abs(b)*(SQRT2_HI-SQRT2_LO)/2
    return q,err

def rat(v):
    if isinstance(v,(float,S.Float)):raise TypeError('exact rational required')
    return S.Rational(v)
@lru_cache(maxsize=4096)
def norm(p):
    return bernstein_bound(S.Matrix([[p]]),s)

@lru_cache(maxsize=4096)
def lower_bernstein(p):
    """Exact polynomial lower bound on the normalized unit slab."""
    poly=S.Poly(p,s,domain=S.QQ)
    n=max(0,int(poly.degree())) if not poly.is_zero else 0
    return min(sum(poly.nth(j)*S.binomial(k,j)/S.binomial(n,j)
                   for j in range(k+1)) for k in range(n+1))
class Ball:
    def __init__(self,p,e=0):
        p=S.sympify(p)
        if p.has(S.Float):raise TypeError('exact rational polynomial required')
        if p.has(S.sqrt(2)):
            p,extra=rational_quadratic(p)
        else:extra=S.S.Zero
        self.p=S.Poly(p,s,domain=S.QQ).as_expr()
        self.e=rat(e)+extra
        assert self.e>=0
    def __add__(self,o):
        if not isinstance(o,Ball):o=Ball(o)
        return Ball(self.p+o.p,self.e+o.e)
    __radd__=__add__
    def __neg__(self):return Ball(-self.p,self.e)
    def __sub__(self,o):return self+-o
    def __mul__(self,o):
        if not isinstance(o,Ball):o=Ball(o)
        return Ball(self.p*o.p,norm(self.p)*o.e+norm(o.p)*self.e+self.e*o.e)
    __rmul__=__mul__
    def truncate(self,n):
        p=S.Poly(self.p,s);q=sum(p.nth(i)*s**i for i in range(n+1))
        return Ball(q,self.e+norm(self.p-q))
    def rounded(self,bits=64):
        scale=S.Integer(2)**bits
        p=S.Poly(self.p,s,domain=S.QQ)
        q=S.S.Zero;error=self.e
        for (k,),v in p.terms():
            w=S.floor(v*scale+S.Rational(1,2))/scale
            q+=w*s**k
            error+=abs(v-w)
        return Ball(q,S.ceiling(error*scale)/scale)
    def inverse(self,lower,degree=4):
        # lower is an independently proved positive lower bound on the TRUE
        # denominator. Approximate reciprocal by geometric polynomial.
        lower=rat(lower);assert lower>0
        a=rat(self.p.subs(s,0));assert a>0
        v=Ball(1)-self*Ball(1/a)
        q=Ball(0);term=Ball(1)
        # Use only approximate polynomial for q; certify actual residual
        # directly, avoiding unnecessary repeated uncertainty expansion.
        for i in range(degree+1):
            q=Ball(q.p+term.p)
            term=Ball(term.p*v.p)
        q=Ball(q.p/a)
        residual=Ball(1)-self*q
        return Ball(q.p,(norm(residual.p)+residual.e)/lower)

def trig(lo,hi,w,degree=32):
    """Global Taylor at zero, exact remainder via derivative <=1.
    Can be pessimistic near end of period; increase degree or use
    local addition formulas with certified centre values.
    """
    lo,hi,w=map(rat,(lo,hi,w));assert lo<=hi and degree>=0
    t=w*(lo+(hi-lo)*s);r=max(abs(w*lo),abs(w*hi))
    e=r**(degree+1)/S.factorial(degree+1)
    c=sum((-1)**(k//2)*t**k/S.factorial(k) for k in range(0,degree+1,2))
    z=sum((-1)**((k-1)//2)*t**k/S.factorial(k) for k in range(1,degree+1,2))
    return Ball(c,e),Ball(z,e)

def harmonic(c,lo,hi,degree=32,derivative=0):
    # c[-k]=conjugate(c[k]), exact rational complex Fourier coefficients.
    assert all(S.expand(c[-k]-S.conjugate(c[k]))==0 for k in range(1,5))
    out=Ball(c[0] if derivative==0 else 0)
    for k in range(1,5):
        v=S.expand((S.I*k)**derivative*c[k]);C,Z=trig(lo,hi,k,degree)
        out=out+2*(S.re(v)*C-S.im(v)*Z)
    return out

def ratios(c,lo,hi,degree=32,reciprocal_degree=4):
    from solar_steelman_history_exact_bounds import ratio_bounds
    lower,_,_=ratio_bounds(c)
    store=harmonic(c,lo,hi,degree)
    derivative=harmonic(c,lo,hi,degree,1)
    inv=store.inverse(lower,reciprocal_degree)
    return inv,derivative*inv

def fixture():
    a=Ball(2+s);b=a.inverse(2,4)
    assert b.e==S.Rational(1,64)
    C,Z=trig(0,1,1,3)
    assert C.p==1-s*s/2 and Z.p==s-s**3/6 and C.e==S.Rational(1,24)
    assert (Ball(s,S.Rational(1,10))*Ball(2,S.Rational(1,10))).e==S.Rational(31,100)
    assert lower_bernstein(2+s)==2
    assert lower_bernstein(s*(1-s))==0
    q=Ball(S.sqrt(2)*s**2+S.Rational(3,2))
    assert q.p==S.Rational(3,2)+(SQRT2_LO+SQRT2_HI)*s**2/2
    assert q.e==(SQRT2_HI-SQRT2_LO)/2
    try:Ball(S.sqrt(3))
    except (TypeError,S.polys.polyerrors.CoercionFailed):pass
    else:raise AssertionError('unadmitted algebraic coefficient')
    print('PASS exact harmonic and Q(sqrt(2)) enclosure primitives')
if __name__=='__main__':fixture()
