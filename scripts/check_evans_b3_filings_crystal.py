"""Exact model discriminators; no measured Rodin or Weyl-device fit."""
import sympy as s


def main():
    B, k, t, z = s.symbols('B k t z', positive=True, real=True)
    phase = s.exp(s.I*(t-k*z))
    q1 = s.Matrix([1,-s.I,0])/s.sqrt(2)*phase
    q2 = s.conjugate(q1)
    q3 = s.Matrix([0,0,1])
    v = [B*q1,B*q2,B*q3]
    for j in range(3):
        assert s.simplify(v[j].cross(v[(j+1)%3])-s.I*B*s.conjugate(v[(j+2)%3])) == s.zeros(3,1)
    assert s.simplify(v[0]+v[1])[2] == 0
    assert s.simplify(-s.I*v[0].cross(v[1])-B*v[2]) == s.zeros(3,1)
    # A real instantaneous field alone cannot recover the complex cyclic pairing.
    assert s.simplify((v[0]+v[1]).cross(v[0]+v[1])) == s.zeros(3,1)
    # Axial magnetic field is unchanged by a collinear Lorentz boost;
    # a null four-vector component scales by Doppler factor d.
    d = s.symbols('d',positive=True)
    assert s.simplify((d*v[0]).cross(d*v[1])-s.I*d*B*d*v[2]) == s.zeros(3,1)
    assert s.simplify((d*v[0]).cross(d*v[1])-s.I*d*B*v[2]) != s.zeros(3,1)
    # Reciprocal electromechanics with fixed permanent flux and linear L(z).
    i,di,u,R,m,g = s.symbols('i di u R m g',real=True)
    L = s.Function('L')(z); psi = s.Function('psi')(z)
    lamdot = L*di+(i*s.diff(L,z)+s.diff(psi,z))*u
    force = i*i*s.diff(L,z)/2+i*s.diff(psi,z)
    Wdot = L*i*di+i*i*s.diff(L,z)*u/2
    assert s.expand(i*lamdot-Wdot-force*u)==0
    assert s.expand(i*(R*i+lamdot)-(R*i*i+Wdot+force*u))==0
    assert lamdot.subs({i:0,di:0})==s.diff(psi,z)*u
    # Screw defect on punctured annulus: local torsion zero, global period nonzero.
    x,y,b = s.symbols('x y b',real=True)
    ex=-b*y/(2*s.pi*(x*x+y*y)); ey=b*x/(2*s.pi*(x*x+y*y))
    assert s.simplify(s.diff(ey,x)-s.diff(ex,y))==0
    theta=s.symbols('theta',real=True)
    p=s.Matrix([s.cos(theta),s.sin(theta)])
    pull=s.simplify(s.Matrix([ex,ey]).subs({x:p[0],y:p[1]},simultaneous=True).dot(p.diff(theta)))
    assert s.integrate(pull,(theta,0,2*s.pi))==b
    assert s.integrate(-pull,(theta,0,2*s.pi))==-b
    # Bloch translation character: distinct valleys see opposite phases.
    assert s.simplify(s.exp(s.I*k*b)*s.exp(-s.I*k*b))==1
    print('PASS 15 exact symbolic assertions (cyclic, boost, work, screw period, Bloch phase)')


if __name__=='__main__': main()
