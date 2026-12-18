"""W35 conditional stress-profile, frozen-flux elasticity and torus scaling."""
import sympy as s
from functools import lru_cache


def profile():
    r=s.symbols('r',positive=True)
    I=4*s.pi/3*(s.integrate(r**4,(r,0,s.Rational(1,2)))+s.integrate(r**3*(1-r),(r,s.Rational(1,2),1)))
    old=s.integrate(4*s.pi*r*r*(1-r*r)**4/8,(r,0,1))
    assert I==s.pi/16 and s.simplify(I/old)==s.Rational(3465,1024)
    print('normalized radial Hessian bound optimum',I,'gain over W34 sufficient norm budget',I/old,flush=True)


def elastic():
    x,y,z=s.symbols('x y z',real=True);X=s.Matrix([x,y,z]);r2=X.dot(X);c=list(X)
    B=(1-r2)*s.Matrix([-y,x,0]);M=B.dot(B)*s.eye(3)/2-B*B.T
    assert s.expand(sum(s.diff(B[i],c[i]) for i in range(3)))==0
    # Lamé lambda=mu, displacement scaled by B_*^2/(mu0 mu).
    pairs=[(i,j) for i in range(4) for j in range(4-i)];cs=s.symbols('a:'+str(2*len(pairs)));w=x*x+y*y
    F=sum(cs[k]*w**i*z**(2*j) for k,(i,j) in enumerate(pairs));H=sum(cs[k+len(pairs)]*w**i*z**(2*j) for k,(i,j) in enumerate(pairs))
    u=s.Matrix([x*F,y*F,z*H]);du=u.jacobian(c);sig=du+du.T+s.trace(du)*s.eye(3);T=sig-M
    div=lambda T:s.Matrix([sum(s.diff(T[i,j],c[j]) for j in range(3)) for i in range(3)])
    rem=lambda p:s.rem(s.Poly(s.expand(p),z),s.Poly(z*z-1+x*x+y*y,z)).as_expr()
    equations=[]
    for p in list(div(T))+[rem(p) for p in T*X]:equations+=s.Poly(p,*c).coeffs()
    sol=s.linsolve(equations,cs);v=list(sol)[0];assert not any(p.free_symbols for p in v)
    sub=dict(zip(cs,v));U=u.subs(sub);ST=(M-sig).subs(sub);D=du.subs(sub)
    assert div(ST).applyfunc(s.expand)==s.zeros(3,1)
    assert all(s.expand(rem(p))==0 for p in ST*X)
    @lru_cache(None)
    def mon(e):
        if any(n%2 for n in e):return 0
        return s.prod(s.gamma(s.Rational(n+1,2)) for n in e)/s.gamma(s.Rational(sum(e)+5,2))
    def integ(p):return s.simplify(sum(a*mon(e) for e,a in s.Poly(s.expand(p),*c).terms()))
    E=B.dot(B)/2;P=z*z-(x*x+y*y)/2
    vals=[integ(E),integ(s.trace(ST)),integ(P*s.trace(ST)),integ(P*E),integ(U.dot(s.Matrix([s.diff(P,i) for i in c]))),integ(s.trace(D)**2/2+s.trace((D+D.T)**2)/4)]
    assert vals==[32*s.pi/945,0,1024*s.pi/343035,-32*s.pi/10395,736*s.pi/68607,122073472*s.pi/231780173625]
    assert s.simplify(integ(s.trace(M*D))-2*vals[-1])==0
    # First variation frozen flux |F B|^2/(2 det F), evaluated at F=I.
    t=s.symbols('t',real=True);A=s.Matrix(3,3,s.symbols('d:9'));b=s.Matrix(s.symbols('b:3'));J=s.eye(3)+t*A
    energy=(J*b).dot(J*b)/(2*J.det());stress=b.dot(b)*s.eye(3)/2-b*b.T
    assert s.expand(s.diff(energy,t).subs(t,0)+s.trace(stress*A))==0
    print('elastic coefficients',list(v),flush=True)
    print('EM energy, stress mono, stress quad, EM quad, rest quad, elastic energy',vals,flush=True)


def torus():
    n=s.symbols('n',positive=True,integer=True);d=n+3
    a=(5*d-7)/(12*(d-1));a1=a.subs(n,1)
    assert a1==s.Rational(13,36) and s.limit(a,n,s.oo)==s.Rational(5,12)
    assert s.simplify(s.limit(a1/a,n,s.oo))==s.Rational(13,15)
    # Coefficient of ADM length for p^2=psi^(4/(d-2)), Einstein base p^(n+2).
    aps=s.pi*(n+1)/(4*(n+2))
    assert s.cancel((n+2)/(n+1)*aps)==s.pi/4
    for k in (1,2,3,6,100):
        print('torus dimensions',k,'max transverse coefficient',a.subs(n,k),'energy ratio',s.factor((a1/a).subs(n,k)),flush=True)


if __name__=='__main__':profile();elastic();torus();print('PASS W35 exact conditional geometry and source checks',flush=True)
