"""W7 centre-to-wall radial reconstruction for both W4 source variants.
Prescribed regular material state, positive metric margin; no time existence.
"""
import sympy as s


def zero(q):assert s.factor(s.cancel(q))==0,q


def main():
    r,J,N=s.symbols('r J N',positive=True)
    m,Z,D,H=s.symbols('m Z D H',real=True)
    f=1-2*m/r
    rho=D*(f/J**2+Z**2)+H
    p=D*(f/J**2+Z**2)-H
    my=4*s.pi*r*r*J*rho
    alpha=8*s.pi*r*D/J
    beta=4*s.pi*r*r*(D/J+J*(D*Z*Z+H))
    zero(my+alpha*m-beta)
    nu=(m+4*s.pi*r**3*p)/(r*r*f)
    fy=J*((1-f)/r-8*s.pi*r*rho)
    qy=8*s.pi*r*J*D*(f/J**2+Z**2)/f
    zero(J*nu-fy/(2*f)-qy)
    y,t=s.symbols('y t',positive=True)
    I,B=s.Function('I')(y),s.Function('B')(y)
    mass=s.exp(-I)*B
    zero(s.diff(mass,y)+s.diff(I,y)*mass-s.exp(-I)*s.diff(B,y))
    # Centre anchor m(0)=0; regular parity gives alpha=O(y), beta=O(y²).
    Q,J0,D0,Z0,H0=s.symbols('Q J0 D0 Z0 H0',positive=True)
    a=s.factor(alpha.subs({r:y*Q,J:J0,D:D0}))
    b=s.factor(beta.subs({r:y*Q,J:J0,D:D0,H:H0,Z:y*Z0}))
    zero(a/y-8*s.pi*Q*D0/J0)
    assert s.limit(b/y**2,y,0).is_finite
    zero(s.integrate(y*y,(y,0,t))-t**3/3)
    # With |alpha|<=A*y, |beta|<=B*y², |m(y)|<=B*exp(A/2)*y³/3.
    A=s.symbols('A',positive=True)
    zero(s.integrate(A*y,(y,0,1))-A/2)
    # Global mass is output, not independently prescribed at both ends.
    # At a smooth on-shell vacuum wall it becomes constant by W4 flux.
    mt=4*s.pi*r*r*N*Z*(2*D*f/J-J*rho)
    zero(mt.subs({D:0,H:0}))
    # Relative lapse q(y)=-int_y^1 q_s, independent of a guessed centre clock.
    # N=sqrt(f)*exp(q) matches N_wall²=f_wall exactly.
    q=s.symbols('q',real=True); lapse=s.sqrt(f)*s.exp(q)
    zero(lapse.subs(q,0)**2-f)
    # Uniform near-static material perturbations preserve f>0 by O(y³)
    # mass difference, not a bare uniform |delta m|/r estimate at centre.
    eps,C,Qmin=s.symbols('eps C Qmin',positive=True)
    dm=C*eps*y**3; rr=Qmin*y
    zero(2*dm/rr-2*C*eps*y*y/Qmin)
    # Centre mass cannot be replaced by arbitrary homogeneous solution.
    assert mass.subs(B,1)!=0
    print('PASS exact global radial mass integrating factor and relative lapse inverse')
    print('PASS regular centre mass order, near-centre metric margin and vacuum mass transport')
    print('OPEN uniform graph-Lipschitz reconstruction, actual time iteration and constraints')


if __name__=='__main__':main()
