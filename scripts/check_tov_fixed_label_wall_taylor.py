"""W5 exact finite Taylor witness for the all-order formal moving collar.
Use scaled stress 8*pi*(D,H), rational arithmetic, fixed wall coordinate
z=1-y and a local exterior clock N_wall=1. No analytic convergence claim.
"""
from fractions import Fraction as F
import math
import sympy as s


class Jet:
    degree=5
    def __init__(self, x=0):
        self.c=x.copy() if isinstance(x,dict) else ({(0,0):F(x)} if x else {})
    @staticmethod
    def cast(x):return x if isinstance(x,Jet) else Jet(x)
    def __add__(self,b):
        b=self.cast(b); c=self.c.copy()
        for k,v in b.c.items():c[k]=c.get(k,F(0))+v
        return Jet({k:v for k,v in c.items() if v})
    __radd__=__add__
    def __neg__(self):return Jet({k:-v for k,v in self.c.items()})
    def __sub__(self,b):return self+-self.cast(b)
    def __rsub__(self,b):return self.cast(b)+-self
    def __mul__(self,b):
        b=self.cast(b); c={}
        for (i,j),v in self.c.items():
            for (k,l),w in b.c.items():
                if i+j+k+l<=self.degree:
                    p=(i+k,j+l);c[p]=c.get(p,F(0))+v*w
        return Jet({k:v for k,v in c.items() if v})
    __rmul__=__mul__
    def inv(self):
        a=self.c.get((0,0),0);assert a
        h=1-self*(1/a); p=Jet(1); result=p
        for _ in range(self.degree):p=p*h;result=result+p
        return result*(1/a)
    def __truediv__(self,b):return self*self.cast(b).inv()
    def __rtruediv__(self,b):return self.inv()*b
    def __pow__(self,n):
        if n<0:return self.inv()**(-n)
        p=Jet(1)
        for _ in range(n):p=p*self
        return p
    def sqrt(self):
        a=self.c[(0,0)]; q=F(math.isqrt(a.numerator),math.isqrt(a.denominator));assert q*q==a
        h=self/a-1;p=Jet(1);result=p;c=F(1)
        for k in range(1,self.degree+1):
            c*=F(3-2*k,2*k);p=p*h;result=result+c*p
        return q*result
    def dt(self):return Jet({(i-1,j):i*v for (i,j),v in self.c.items() if i})
    def dz(self):return Jet({(i,j-1):j*v for (i,j),v in self.c.items() if j})
    def col(self,k):return Jet({(i,0):v for (i,j),v in self.c.items() if j==k})
    def trunc(self,n):return Jet({k:v for k,v in self.c.items() if sum(k)<=n})
    def iszero(self,n):return not self.trunc(n).c


def coefficients(repaired):
    y,r=s.symbols('y r');l=s.Rational(1,10);x=y*y
    rho=l*(l+2)*(1-x);pr=-l*(1-x)**2
    f0=1-l*(l+2)*(x/3-x*x/5)
    P=(l+2)*(s.Rational(1,3)-x/5)/2-(1-x)**2/2
    pt=pr+y*s.diff(pr,y)/2+x*l*(rho+pr)*P/(2*f0)
    a=(rho+pt)/2;d=(rho+pr)/(2*f0);V=rho-2*a-d*f0
    c=l*(1-x)/2 if repaired else 0;b=x/r**2-1
    D=d+2*c*b/f0;H=2*a*x/r**2+V+c*(b*b-2*b)
    K=s.cancel(D/(1-x));L=s.cancel(s.diff(H,y)/s.diff(D,y))
    def compile_rat(expr):
        num,den=s.fraction(s.cancel(expr))
        terms=lambda p:[(i,j,F(v)) for (i,j),v in s.Poly(p,y,r).terms()]
        a,b=terms(num),terms(den)
        def calc(ts,Y,R):return sum((v*Y**i*R**j for i,j,v in ts),Jet())
        return lambda Y,R:calc(a,Y,R)/calc(b,Y,R)
    return tuple(compile_rat(q) for q in (D,H,s.diff(K,y)/K,s.diff(K,r)/K,L))


def run(repaired, velocity, order):
    Jet.degree=order+1
    t=Jet({(1,0):F(1)});z=Jet({(0,1):F(1)});y=1-z
    dc,hc,ky,kr,lc=coefficients(repaired)
    R=1+velocity*t+F(1,50)*t*t;v=R.dt()
    L0=lc(Jet(1),Jet(1)).c[(0,0)]
    M=(1-L0-velocity**2)/2
    assert M>0
    fw=1-2*M/R;J0=((fw-v*v)/lc(Jet(1),R)).sqrt();Z0=-v/J0
    r,J,Z,m,N=R,J0,Z0,Jet(M),Jet(1)
    def data(r,J,Z,m,N):
        f=1-2*m/r;D=dc(y,r);H=hc(y,r)
        rho=D*(f/J**2+Z**2)+H;p=D*(f/J**2+Z**2)-H
        nu=(m+r**3*p/2)/(r*r*f);fr=(1-f)/r-r*rho;ft=-2*r*D*f*N*Z/J
        C=f/J**2-Z**2-lc(y,r)
        return f,D,rho,nu,fr,ft,C
    def residual(r,J,Z,m,N):
        f,D,rho,nu,fr,ft,C=data(r,J,Z,m,N)
        regular=N*(C*(1/(1+y)+ky(y,r))/2+f/J*kr(y,r)+fr/(2*J)+f/J*(2/r+nu))+Z*ft/(2*f)
        return (J.dt()-N*Z*J.dz()-N*J*Z.dz()+N*nu*Z*J*J,
                z*(Z.dt()-N*Z*Z.dz()-N*f/J**3*J.dz()-regular)+N*C/2)
    # Constraint coefficients at order k depend only on U_0,...,U_(k-1).
    # The two evolution equations (multiply first by z) at z^k have
    # coefficient -(k I+P)A on U_k. Use exact reverse solve.
    for k in range(1,order+1):
        f,D,rho,nu,fr,ft,C=data(r,J,Z,m,N)
        n=order-k+1
        r=r+z**k*((-J).col(k-1)/k).trunc(n)
        m=m+z**k*((-r*r*J*rho/2).col(k-1)/k).trunc(n)
        N=N+z**k*((-N*J*nu).col(k-1)/k).trunc(n)
        e1,e2=residual(r,J,Z,m,N)
        b1=e1.col(k-1)/k;b2=e2.col(k)/(k+1)
        # A0^-1 times diagonal inverse, with N0=1.
        a=Z0;b=J0;c=fw/J0**3;det=a*a-b*c
        jk=(a*b1-b*b2)/det;zk=(-c*b1+a*b2)/det
        J=J+z**k*jk.trunc(n);Z=Z+z**k*zk.trunc(n)
    f,D,rho,nu,fr,ft,C=data(r,J,Z,m,N)
    e1,e2=residual(r,J,Z,m,N)
    # Independent residual replay, no re-solving on the final jets.
    assert e1.iszero(order-1),e1.trunc(order-1).c
    assert e2.iszero(order),e2.trunc(order).c
    assert (r.dz()+J).iszero(order-1)
    assert (m.dz()+r*r*J*rho/2).iszero(order-1)
    assert (N.dz()+N*J*nu).iszero(order-1)
    assert (r.dt()+N*Z*J).iszero(order-1)
    # Mass evolution is a separate residual, not used in radial integration.
    mt=N*Z*r*r*(2*D*f/J-J*rho)/2
    assert (m.dt()-mt).iszero(order-1),(m.dt()-mt).trunc(order-1).c
    assert C.col(0).iszero(order)
    assert f.c[(0,0)]>0 and J.c[(0,0)]>0
    print('PASS', 'repaired' if repaired else 'bare', 'signed speed',velocity,'order',order,'exact collar jets, independent constraints and mass evolution',flush=True)


def main():
    # Algebraic all-order coefficient and determinant (formal recurrence).
    k,N,J,f=s.symbols('k N J f',positive=True);Z=s.symbols('Z',real=True)
    A=N*s.Matrix([[Z,J],[f/J**3,Z]]);P=s.diag(0,1)
    assert s.factor(((k*s.eye(2)+P)*A).det()+k*(k+1)*N*N*(f/J**2-Z**2))==0
    for repaired in (False,True):
        for v in (F(-1,10),F(1,10)):run(repaired,v,5)
    print('OPEN analytic convergence, centre-to-wall global solve and uniform nonlinear graph estimate')

if __name__=='__main__':main()
