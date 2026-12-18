"""W6 regular centre and spherical two-face corner geometry.
Both action variants, assuming smooth centre parity and matched embeddings.
No nonlinear centre-to-wall estimates or general nonspherical corner claim.
"""
import sympy as s


def zero(q):assert s.cancel(q)==0,s.factor(q)


def main():
    y,r,q,c,a,d,F=s.symbols('y r q c a d F',positive=True)
    b=y*y/r**2-1
    # W4 repair: at the centre F0=1, a0=d0. Coefficients depending on y²
    # contribute O(y) to explicit label derivatives, not a 1/y residue.
    for cc in (0,c):
        D=d+2*cc*b/F; H=2*a*y*y/r**2+cc*(b*b-2*b)
        leading=(-s.diff(D,y)/q**2+s.diff(H,y)-2*s.diff(D,r)/q-4*D/(q*r))*y
        residue=s.cancel(leading.subs({r:y*q,F:1}))
        zero(residue-4*(a-d)/q**2)
        zero(residue.subs(a,d))
        assert residue!=0
    # Actual central source equality: original pt=pr at x=0 and F0=1.
    x,l=s.symbols('x l',positive=True); p=l/(8*s.pi)
    rho=(l+2)*p*(1-x);pr=-p*(1-x)**2
    f0=1-l*(l+2)*(x/3-x*x/5)
    pot=(l+2)*(s.Rational(1,3)-x/5)/2-(1-x)**2/2
    pt=pr+x*s.diff(pr,x)+x*l*(rho+pr)*pot/(2*f0)
    zero(((rho+pt)/2-(rho+pr)/(2*f0)).subs(x,0))
    # With r=y*q(y²), J=q+2*y²*q', Z=y*v(y²), m=y³*mu(y²),
    # f and N are even, J_y odd. The cancelled residue leaves S=O(y).
    q0,q1,v0,v1,mu,N=s.symbols('q0 q1 v0 v1 mu N',positive=True)
    R=y*(q0+q1*y*y); J=s.diff(R,y); Z=y*(v0+v1*y*y); m=y**3*mu
    f=s.cancel(1-2*m/R)
    zero(f.subs(y,-y)-f);zero(J.subs(y,-y)-J)
    zero(Z.subs(y,-y)+Z);zero(s.diff(J,y).subs(y,-y)+s.diff(J,y))
    zero(((-N*Z*J)/y).subs(y,-y)-(-N*Z*J)/y)
    assert s.limit(f,y,0)==1
    # At the spherical wall, an exterior-normalized clock N²=f and
    # matched positive f give the same proper boost between slice and wall.
    f,v=s.symbols('f v',positive=True); u=s.symbols('u',real=True)
    # u is proper radial wall velocity; U^hat=(sqrt(1+u²/f),u/sqrt(f)).
    eta=s.asinh(u/s.sqrt(f)); beta=u/s.sqrt(f+u*u)
    zero(s.cosh(eta)**2-s.sinh(eta)**2-1)
    zero(s.sinh(eta)-u/s.sqrt(f));zero(s.tanh(eta)**2-beta**2)
    zero((f*beta)**2-f*f*u*u/(f+u*u))
    # Same wall embedding and matched f fixes oriented Hayward boost.
    # Opposite outward normals reverse the sign; equal sphere area cancels.
    R,G=s.symbols('R G',positive=True); area=4*s.pi*R*R
    corner=area*eta/(8*s.pi*G)
    zero(corner+corner.subs(u,-u))
    assert s.simplify(corner.subs(u,v)-corner.subs(u,2*v))!=0
    print('PASS bare/repaired centre pole cancellation from actual central isotropy')
    print('PASS smooth centre parity in fixed material coordinates')
    print('PASS conditional matched spherical boost corner cancellation, signed mismatch control')
    print('OPEN global nonlinear energy and nonspherical corner variations')


if __name__=='__main__':main()
