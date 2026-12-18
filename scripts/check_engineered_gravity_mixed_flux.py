"""W36: W35 frozen-flux elastic ball, mixed magnetic quadrupole null.
Exact leading static elasticity; reduced LC reservoir is conditional, not full Maxwell-GR.
"""
import sympy as s
from functools import lru_cache
import numpy as np
from scipy.integrate import solve_ivp

x,y,z=s.symbols('x y z',real=True)
X=s.Matrix([x,y,z]); c=list(X); r2=X.dot(X); P=z*z-(x*x+y*y)/2
I=s.eye(3); w=x*x+y*y; gp=s.Matrix([P.diff(i) for i in c])

def sig(U):
    D=U.jacobian(c);return D+D.T+s.trace(D)*I

def div(T):return s.Matrix([sum(T[i,j].diff(c[j]) for j in range(3)) for i in range(3)])
def rem(p):return s.rem(s.Poly(s.expand(p),z),s.Poly(z*z-1+x*x+y*y,z)).as_expr()
def curl(A):return s.Matrix([A[2].diff(y)-A[1].diff(z),A[0].diff(z)-A[2].diff(x),A[1].diff(x)-A[0].diff(y)])
@lru_cache(None)
def mon(e):
    if any(n%2 for n in e):return 0
    return s.prod(s.gamma(s.Rational(n+1,2)) for n in e)/s.gamma(s.Rational(sum(e)+5,2))
def integ(p):return s.simplify(sum(a*mon(e) for e,a in s.Poly(s.expand(p),*c).terms()))

def solve(U,body,traction,cs):
    S=sig(U);eq=[]
    for p in list(div(S)-body)+[rem(p) for p in S*X-traction]:eq+=s.Poly(p,*c).coeffs()
    v=list(s.linsolve(eq,cs))[0];assert not set(cs).intersection(set().union(*(p.free_symbols for p in v)))
    U=U.subs(dict(zip(cs,v)),simultaneous=True);S=sig(U)
    assert all(s.expand(q)==0 for q in div(S)-body)
    assert all(s.expand(rem(q))==0 for q in S*X-traction)
    return U

def adjoints():
    a=s.symbols('a:6');U=s.Matrix([x*(a[0]+a[1]*w+a[2]*z*z),y*(a[0]+a[1]*w+a[2]*z*z),z*(a[3]+a[4]*w+a[5]*z*z)])
    V=solve(U,-gp,s.zeros(3,1),a);W=solve(U,5*gp,5*P*X,a)
    return V,W

def stress(B):return B.dot(B)/2*I-B*B.T

def moments(B,V,W):
    M=stress(B)
    return [integ(B.dot(B)/2)/s.pi,integ(s.trace(M*V.jacobian(c)))/s.pi,integ(P*s.trace(M)-s.trace(M*W.jacobian(c)))/s.pi,integ(P*B.dot(B)/2)/s.pi]

def run():
    V,W=adjoints();a,b=s.symbols('a b',real=True);axis=s.Matrix([-y,x,0]);T=(1-r2)*axis;B=curl((1-r2)**2*axis)
    for field in (T,B):
        assert s.expand(sum(field[i].diff(c[i]) for i in range(3)))==0
        assert all(s.expand(rem(q))==0 for q in field)
    vals=moments(a*T+b*B,V,W)
    expected=[32*a*a/945+512*b*b/2079,736*a*a/68607-518656*b*b/4459455,1024*a*a/343035+77824*b*b/4459455,-32*a*a/10395-512*b*b/135135]
    assert all(s.expand(i-j)==0 for i,j in zip(vals,expected))
    k=s.Rational(1495,16208);sub={a:1,b:s.sqrt(k)};v=[s.simplify(q.subs(sub)) for q in vals]
    assert v[1]==0 and v[2]+v[3]==s.Rational(4096,3510045)
    assert s.factor((v[2]+v[3])/v[0])==s.Rational(64,3103)
    # Full mixed stress, including torsional shear; solve independent parity sectors.
    pairs=[(i,j) for i in range(5) for j in range(5-i)];cs=s.symbols('u:'+str(2*len(pairs)))
    F=sum(cs[t]*w**i*z**(2*j) for t,(i,j) in enumerate(pairs));H=sum(cs[t+len(pairs)]*w**i*z**(2*j) for t,(i,j) in enumerate(pairs))
    U0=s.Matrix([x*F,y*F,z*H]);M0=stress(T)+k*stress(B)
    U=solve(U0,div(M0),M0*X,cs)
    ps=[(i,j) for i in range(4) for j in range(4-i)];ds=s.symbols('d:'+str(len(ps)));D=z*axis*sum(ds[t]*w**i*z**(2*j) for t,(i,j) in enumerate(ps))
    Mc=stress(T+B)-stress(T)-stress(B);Uc=solve(D,div(Mc),Mc*X,ds)
    U=U+s.sqrt(k)*Uc;M=stress(T+s.sqrt(k)*B);S=M-sig(U)
    assert all(s.simplify(s.expand(q))==0 for q in div(S))
    assert all(s.simplify(s.expand(rem(q)))==0 for q in S*X)
    assert integ(U.dot(gp))==0 and integ(s.trace(S))==0
    assert s.simplify(integ(P*s.trace(S))/s.pi-v[2])==0
    J=s.simplify(integ(s.trace(M*U.jacobian(c)))/2/s.pi)
    assert J>0
    print('mixed exact moments / pi',v,'elastic relaxation coefficient / pi',J,flush=True)
    print('PASS 40 coefficients, full shear, traction, adjoint and direct mass-null moments',flush=True)
    # Reduced single generalized flux coordinate on the selected ray.
    # Normalized potential V(l)=l^2/2-gamma*l^4; elastic minimized at O(l^2).
    gamma=float(J/(4*v[0]**2*s.pi));amp=.02
    def pot(l):return .5*l*l-gamma*l**4
    def rhs(t,y):return [y[1],-y[0]+4*gamma*y[0]**3]
    def event(t,y):return y[0]
    event.direction=-1
    assert 1-12*gamma*amp**2>0
    sol=solve_ivp(rhs,(0,8),[amp,0.],events=event,rtol=1e-11,atol=1e-13,dense_output=True)
    period=4*sol.t_events[0][0];clock=np.linspace(0,period,1001);l,p=sol.sol(clock)
    err=np.max(abs(.5*p*p+pot(l)-pot(amp)));assert err<1e-11
    assert abs(l[-1]-amp)<1e-10 and abs(p[-1])<1e-10
    print('conditional lossless reduced LC period',period,'energy error',err,'mean square',np.trapezoid(l*l,clock)/period,flush=True)
    G=6.67430e-11;c0=299792458.;g=9.80665;R=1.;r=2.;ratio=float(s.Rational(64,3103))
    # Equator quadrupole only: outward radial acceleration=3G Q/(2c^2 r^4).
    EB=2*c0*c0*g*r**4/(3*G*ratio*R**2)
    print('equatorial 1g quadrupole-only magnetic energy J',EB,'not total source energy or feasible field',flush=True)
    print('PASS W36 mixed geometry and reduced reservoir controls',flush=True)

if __name__=='__main__':run()
