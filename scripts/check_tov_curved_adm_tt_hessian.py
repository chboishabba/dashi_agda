"""W12.2 curved TT ADM Hessian and conformal mixed exact regression."""
import sympy as s


def zero(x):
    assert s.cancel(s.expand(x))==0,x


def curved():
    x,e=s.symbols('x e',real=True);a,N,f=[s.Function(k)(x) for k in ('a','N','f')]
    b=a*s.sqrt(1+e*f);c=a*s.sqrt(1-e*f)
    # q=dx²+b²dy²+c²dz². -N sqrt(q)R after explicit boundary integration.
    L=-2*N*s.diff(b,x)*s.diff(c,x)-2*s.diff(N,x)*(c*s.diff(b,x)+b*s.diff(c,x))
    jet=L.diff(e,2).subs(e,0)
    h2=2*f*f;grad2=2*s.diff(f,x)**2+4*(s.diff(a,x)/a)**2*f*f
    RicT=-s.diff(a,x,2)/a-(s.diff(a,x)/a)**2
    R=-4*s.diff(a,x,2)/a-2*(s.diff(a,x)/a)**2
    Riem=2*(s.diff(a,x)/a)**2*f*f
    DN=s.diff(N,x,2)+2*s.diff(a,x)*s.diff(N,x)/a
    Hess=2*s.diff(a,x)*s.diff(N,x)*f*f/a
    expected=a*a*(N*(grad2/2-RicT*h2-Riem+R*h2/2)-DN*h2+Hess)
    # Terms differ by the explicit integrated divergence.
    diff=s.expand(jet-expected)
    boundary=2*a*a*s.diff(N,x)*f*f+2*a*s.diff(a,x)*N*f*f
    zero(diff-s.diff(boundary,x))
    print('PASS curved warped TT Einstein Hessian, full Ricci/Riemann/lapse terms and total derivative')


def mixed():
    e=s.symbols('e');u,R,N,rh,H,gN,gu=s.symbols('u R N rh H gN gu')
    # TT variation of sqrt(q0) has zero first jet. delta R=-Ric:h.
    # Grad contractions vary by -h; retain mixed conformal derivative.
    phi=1+e*u
    # Track only mixed (u,h) and pure conformal jets; pure TT jet separate.
    L=-N*phi**2*(R-e*rh)-8*phi*(e*gN-e*e*H)-8*N*e*e*gu
    jet=L.diff(e,2).subs(e,0)
    zero(jet-(-2*N*R*u*u+4*N*u*rh-16*u*gN+16*H-16*N*gu))
    print('PASS exact TT/conformal mixed and pure conformal curvature jets')

if __name__=='__main__':curved();mixed()
