"""Exact interval checks for corrected BMOR/EP bounded-height constants.
Not a Lean proof or a certificate for the full EP analytic estimate.
"""
from fractions import Fraction as F
from math import factorial
import sympy as sp


def log_bounds(x, n=80):
    x=F(x)
    if x<1:
        lo,hi=log_bounds(1/x,n)
        return -hi,-lo
    z=(x-1)/(x+1)
    lo=2*sum((z**(2*j+1)/(2*j+1) for j in range(n)),F(0))
    return lo,lo+2*z**(2*n+1)/((2*n+1)*(1-z*z))


def exp_bounds(x, n=24):
    x=F(x)
    assert 0<=x<n+2
    lo=sum((x**j/factorial(j) for j in range(n+1)),F(0))
    return lo,lo+x**(n+1)/factorial(n+1)/(1-x/(n+2))


class I:
    def __init__(self, a, b=None):
        lo=F(a); hi=F(a if b is None else b)
        assert lo<=hi
        grid=10**24
        self.a=F((lo*grid).__floor__(),grid)
        self.b=F((hi*grid).__ceil__(),grid)
    def __add__(self, other):
        o=as_i(other); return I(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self): return I(-self.b,-self.a)
    def __sub__(self, o): return self+-as_i(o)
    def __rsub__(self, o): return as_i(o)+-self
    def __mul__(self, other):
        o=as_i(other); p=[a*b for a in (self.a,self.b) for b in (o.a,o.b)]
        return I(min(p),max(p))
    __rmul__=__mul__
    def __truediv__(self, o):
        o=as_i(o); assert o.a*o.b>0
        return self*I(1/o.b,1/o.a)
    def __rtruediv__(self, o): return as_i(o)/self
    def log(self): return I(log_bounds(self.a)[0],log_bounds(self.b)[1])
    def exp(self): return I(exp_bounds(self.a)[0],exp_bounds(self.b)[1])
    def sq(self): return self*self if self.a>=0 or self.b<=0 else I(0,max(self.a**2,self.b**2))


def as_i(o): return o if isinstance(o,I) else I(o)


def main():
    p=I('3.14159265358979323846','3.14159265358979323847')
    a=F(5,7); c=F('.247'); H=(2*p).log(); L=I(a).log()
    B=(L-H-1)*a/p+c*L+F('6.894')
    P=(L.sq()*F(1,2)+(-H-1)*L)/p-(c*(L+1)+F('6.894'))/a
    K=F(3,5)*B-P+(-H-1)/p
    C=(1-L+F(3,5)*a)/p+2*c
    assert C.b<F('1.056') and K.b<F('12.310') and (H/p).a>F('.585')
    assert (2*c*H).a>F('.9079') and (2*c*H).b<F('.9080')
    l2=I(2).log(); t=(F('.577')*l2).exp(); U=t+F('9.509')
    assert t.a>F(7,5)
    assert (U.log().sq()-l2.sq()*F(1,3)).b<F('5.591')
    assert (U.log()-F('.577')*l2).b<F('1.999')
    t0=I(F(7,5)); W=t0+F('9.509')
    assert (W*t0.log()-t0*W.log()).a>0
    assert (F('5.591')/(2*p)+F('12.310')).b<F('13.200')
    assert (F('.577')/p).b<F('.184') and (F('1.999')/p+F('1.056')).b<F('1.693')
    assert F('.585')*F('.577')>F('.337') and F('.577')**2<F(1,3)
    # All symbolic identities on the literal corrected envelope.
    v,k,z,d=sp.symbols('v k z d', positive=True)
    env=v/z*(sp.log(v)+k-1)+sp.Rational(247,1000)*(sp.log(v)+k)+d
    prim=(sp.log(v)**2/2+(k-1)*sp.log(v))/z-(sp.Rational(247,1000)*(k+sp.log(v)+1)+d)/v
    assert sp.simplify(sp.diff(prim,v)-env/v**2)==0
    assert sp.simplify(env/v+prim-((sp.log(v)**2/2+k*sp.log(v)+k-1)/z-sp.Rational(247,1000)/v))==0
    assert sp.simplify(sp.diff(sp.Rational(3,5)*env.subs(v,sp.Rational(5,7))-prim.subs(v,sp.Rational(5,7)),d)-2)==0
    print('PASS 14 interval/rational inequalities and 3 symbolic identities')


if __name__=='__main__': main()
