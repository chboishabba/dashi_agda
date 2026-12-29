"""W3.4 original material Noether -> Einstein mass-constraint propagation.

Spherical polar-areal Einstein + SAME original sigma-model W=a,d,V:
 C := rho_t - (2/r^2) (r^2*d*f*Y_t*Y_r)_r
    = Y_t*Euler + d*[Y_t*Y_r*(2*f*nu-f_r)
                     + f_t*(Y_r^2+Y_t^2/(f*N^2))].
The Einstein radial mass, lapse and mixed flux equations kill the bracket.
No assumption of independent matter continuity, no time-evolution theorem.
"""
import sympy as s


def zero(expr):
    value=s.factor(s.cancel(expr))
    assert value==0,value


def main():
    r=s.symbols('r',positive=True)
    Y,U,Yr,Ur,Yrr,Acc,F,Fr,Ft,N,Q,nu=s.symbols(
        'Y U Yr Ur Yrr Acc F Fr Ft N Q nu',real=True)
    d,a,V=[s.Function(n)(Y*Y) for n in ('d','a','V')]
    W=d*(F*Yr**2-U**2/N**2)+2*a*Y**2/r**2+V
    rho=s.expand(W+2*d*U**2/N**2)
    pr=s.expand(d*(F*Yr**2+U**2/N**2)-2*a*Y**2/r**2-V)
    radial_flux=-2*d*F*U*Yr
    def dt(expr):
        return sum(s.diff(expr,x)*dx for x,dx in (
            (Y,U),(U,Acc),(Yr,Ur),(F,Ft),(N,N*Q)))
    def dr(expr):
        return (s.diff(expr,r)
            +sum(s.diff(expr,x)*dx for x,dx in (
                (Y,Yr),(U,Ur),(Yr,Yrr),(F,Fr),(N,N*nu))))
    # The time-jet uses the original action source, not an independent rho.
    mass_commutator=s.expand(dt(rho)+dr(radial_flux)+2*radial_flux/r)
    euler_rest=(
        s.diff(d,Y)*(-F*Yr**2+U**2/N**2)
        +2*Y**2*s.diff(a,Y)/r**2+4*a*Y/r**2+s.diff(V,Y)
        -d*Fr*Yr-2*d*F*Yrr-2*d*F*Yr*(2/r+nu)
        -2*d*U*Q/N**2-d*U*Ft/(F*N**2))
    euler=2*d*Acc/N**2+euler_rest
    geometric=d*(U*Yr*(2*F*nu-Fr)+Ft*(Yr**2+U**2/(F*N**2)))
    zero(mass_commutator-U*euler-geometric)
    # The Einstein equations are independent source constraints.
    fr_E=(1-F)/r-8*s.pi*r*rho
    nu_E=((1-F)/2+4*s.pi*r*r*pr)/(r*F)
    ft_E=-16*s.pi*r*d*F*U*Yr
    zero(geometric.subs({Fr:fr_E,nu:nu_E,Ft:ft_E},
                        simultaneous=True))
    zero(mass_commutator.subs(Acc,-N**2*euler_rest/(2*d))
        .subs({Fr:fr_E,nu:nu_E,Ft:ft_E},simultaneous=True))
    # Remove any one of the three geometrical source conditions and
    # the resulting algebra MUST still detect an unpaid obligation.
    baseline={Fr:fr_E,nu:nu_E,Ft:ft_E}
    altered=dict(baseline); altered[Ft]=0
    assert s.factor(geometric.subs(altered,simultaneous=True))!=0
    altered=dict(baseline); altered[nu]=0
    assert s.factor(geometric.subs(altered,simultaneous=True))!=0
    altered=dict(baseline); altered[Fr]=0
    assert s.factor(geometric.subs(altered,simultaneous=True))!=0
    # Without Euler, a freely specified acceleration remains observable.
    assert s.diff(mass_commutator,Acc)==2*d*U/N**2
    # All q=Nt/N terms cancel through Euler, no temporal lapse gauge
    # choice was made to obtain conservation.
    assert s.simplify(s.diff(mass_commutator-U*euler,Q))==0
    print("PASS exact original-action Noether/mass-integrability identity")
    print("PASS Einstein radial+lapse+momentum and Euler pay conserved mass")
    print("PASS four negative controls: omitted flux/lapse/mass/Euler")
    print("OPEN finite-time material-Einstein wellposedness and moving GHY")


if __name__=='__main__':
    main()
