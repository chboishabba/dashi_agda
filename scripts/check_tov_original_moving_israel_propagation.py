"""W3.8 conditional original-source mass/Israel propagation on a moving wall.
Uses original a,d,V vacuum material level and spherical Einstein equations.
One initial mass match and matched wall clock/embedding assumed; this does
NOT establish existence of a common moving Einstein-matter spacetime.
"""
import sympy as s

def zero(q):
    assert s.simplify(s.factor(q))==0,s.factor(q)

def main():
    R,f,N,M,v,acc=s.symbols('R f N M v acc',positive=True)
    rho,p,j=s.symbols('rho p j',real=True)
    # Source-derived Einstein radial and time mass constraints.
    mt=-4*s.pi*R*R*N*s.sqrt(f)*j
    mr=4*s.pi*R*R*rho
    ut=s.sqrt(f+v*v)/(N*s.sqrt(f))
    wall_mass_rate=s.factor(mt*ut+mr*v)
    zero(wall_mass_rate.subs({rho:0,j:0}))
    assert s.factor(wall_mass_rate.subs({rho:1,j:0}))!=0
    assert s.factor(wall_mass_rate.subs({rho:0,j:1}))!=0
    # No mass transfer through material vacuum wall retains initial M.
    fr_ext=2*M/R**2
    fr_in=fr_ext-8*s.pi*R*rho
    nu_ext=M/(R*R*f)
    nu_in=(M+4*s.pi*R**3*p)/(R*R*f)
    ft_in=8*s.pi*R*N*s.sqrt(f)*j
    def kt(nu,fr,ft):
        return (acc+(f+v*v)*nu-fr*v*v/(2*f)-ft*ut*v/f)/s.sqrt(f+v*v)
    jump=s.factor(kt(nu_in,fr_in,ft_in)-kt(nu_ext,fr_ext,0))
    expected=4*s.pi*R*((f+v*v)*p+v*v*rho-2*v*s.sqrt(f+v*v)*j)/(f*s.sqrt(f+v*v))
    zero(jump-expected)
    zero(jump.subs({rho:0,p:0,j:0}))
    assert s.factor(jump.subs({rho:0,p:1,j:0}))!=0
    # Material regularity does not assert that the exterior M initially
    # equals the interior m; check the independent angular mass obstruction.
    mi,mo=s.symbols('mi mo',positive=True)
    fi=1-2*mi/R;fo=1-2*mo/R
    delta_angular_sq=(fi+v*v)/R**2-(fo+v*v)/R**2
    zero(delta_angular_sq-2*(mo-mi)/R**3)
    assert s.factor(delta_angular_sq.subs({mi:1,mo:2}))!=0
    # If mass matched, common clock N²=f, wall acceleration and velocity,
    # and regular source vacuum, both principal curvatures match.
    W=s.symbols('W',positive=True)
    zero(s.sqrt(fi+v*v).subs(mi,M)-s.sqrt(fo+v*v).subs(mo,M))
    zero((kt(nu_in,fr_in,ft_in)-kt(nu_ext,fr_ext,0)).subs({rho:0,p:0,j:0}))
    # Radial lapse matching follows from the original radial pressure
    # constraint, but a common induced clock remains additional data.
    zero((nu_in-nu_ext).subs(p,0))
    assert s.factor((nu_in-nu_ext).subs(p,1))!=0
    print('PASS original vacuum material wall implies no enclosed-mass loss')
    print('PASS conditional moving spherical Israel temporal+angular matching')
    print('PASS independent mass, clock and nonvacuum source nonpromotion guards')
    print('OPEN evolved material wall embedding, complete GHY/corners, regular graph PDE')

if __name__=='__main__':main()
