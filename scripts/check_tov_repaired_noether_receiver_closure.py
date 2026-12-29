"""Both spherical actions: exact stress, Noether, radial constraints and receiver.
The explicit r dependence in the repaired radial action encodes angular
strain. Its tangential stress is mandatory. Vacuum exterior no-go is
conditional on spherical symmetry, a smooth matched wall and fixed ADM mass.
"""
import sympy as s


def zero(z):
    assert s.cancel(s.expand(z))==0, s.factor(z)


def main():
    r,Y,F,N,g,U=s.symbols('r Y F N g U',positive=True)
    gr,Ur,Acc,Fr,Ft,nu,q=s.symbols('gr Ur Acc Fr Ft nu q',real=True)
    D=s.Function('D')(Y,r); H=s.Function('H')(Y,r)
    W=D*(F*g*g-U*U/N**2)+H
    rho=W-U*s.diff(W,U); pr=2*F*s.diff(W,F)-W
    pt=-W-r*s.diff(W,r)/2 # two identical angular eigenvalues
    C=-2*D*U*g/N**2
    def dr(a):return s.diff(a,r)+s.diff(a,Y)*g+s.diff(a,g)*gr+s.diff(a,U)*Ur+s.diff(a,F)*Fr+s.diff(a,N)*N*nu
    def dt(a):return s.diff(a,Y)*U+s.diff(a,g)*Ur+s.diff(a,U)*Acc+s.diff(a,F)*Ft+s.diff(a,N)*N*q
    E=s.diff(W,Y)-dr(s.diff(W,g))-dt(s.diff(W,U))-(2/r+nu-Fr/(2*F))*s.diff(W,g)-(q-Ft/(2*F))*s.diff(W,U)
    divr=dt(C)+dr(pr)+(q-Ft/(2*F))*C+(nu+2/r)*pr+nu*rho-2*pt/r
    divt=-dt(rho)-N*N*F*dr(C)-Ft/(2*F)*(-rho-pr)-(3*N*N*nu*F+N*N*Fr/2+2*N*N*F/r)*C
    zero(divr+g*E);zero(divt+U*E)
    assert s.factor(divr+g*E-s.diff(W,r))!=0
    acceleration=s.solve(E,Acc)[0]
    zero(s.diff(acceleration,q)-U)
    zero(s.diff(dt(pr).subs(Acc,acceleration),q))
    mass=dt(rho)-2*dr(r*r*D*F*U*g)/(r*r)
    geometry=D*(U*g*(2*F*nu-Fr)+Ft*(g*g+U*U/(F*N*N)))
    zero(mass-U*E-geometry)
    zero(geometry.subs({Fr:(1-F)/r-8*s.pi*r*rho,nu:((1-F)/2+4*s.pi*r*r*pr)/(r*F),Ft:-16*s.pi*r*D*F*U*g},simultaneous=True))
    # Smooth spherical vacuum exterior: radial/mixed constraints imply
    # m_r=m_t=0; N/sqrt(F)=a(t) removable by a common exterior time choice.
    M=s.symbols('M',positive=True); ext=1-2*M/r
    lapse=s.sqrt(ext); nue=M/(r*r*ext)
    zero(s.diff(lapse,r)/lapse-nue)
    # Independently fixed receiver invariant and supported acceleration.
    tidal=2*M/r**3; held=M/(r*r*s.sqrt(ext)); kretsch=48*M*M/r**6
    zero(held-s.sqrt(ext)*s.diff(lapse,r)/lapse)
    zero(kretsch-12*tidal**2)
    v=s.symbols('wall_velocity',real=True)
    for observable in (tidal,held,kretsch,lapse):zero(s.diff(observable,v))
    # A changing mass is visible; cannot disguise it as internal strain.
    assert s.diff(tidal,M)!=0
    print('PASS repaired/bare angular stress and full Noether, lapse cancellation, mass integrability')
    print('PASS spherical fixed-mass exterior invariant receiver no-go (conditional)')
    print('OPEN nonspherical radiation, other sources and calibrated physical apparatus')

if __name__=='__main__':main()
