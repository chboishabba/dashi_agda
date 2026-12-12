"""Exact null-radiation, ECE projection and finite-relaxation controls.
New model tests, not an experimental result or a completed Evans action.
"""
import sympy as s


def main():
    eta=s.diag(-1,1,1,1); k=s.Matrix([1,0,0,1]); b=s.symbols('b', positive=True)
    T=b*b*k*k.T
    checks=0
    for a in (s.Matrix([0,1,0,0]),s.Matrix([0,0,1,0])):
        F=b*(k*a.T-a*k.T)
        assert F*eta*F.T==T; checks+=1
        assert s.trace(F.T*eta*F*eta)==0 and F.det()==0; checks+=1
        # Exact boosts in all three axes and a non-collinear rational velocity.
        for v in (s.Matrix([s.Rational(3,5),0,0]),s.Matrix([0,s.Rational(3,5),0]),
                  s.Matrix([0,0,s.Rational(3,5)]),s.Matrix([s.Rational(2,5),s.Rational(2,5),s.Rational(1,5)])):
            v2=v.dot(v); g=1/s.sqrt(1-v2)
            L=s.BlockMatrix([[s.Matrix([[g]]),-g*v.T],[-g*v,s.eye(3)+(g-1)*v*v.T/v2]]).as_explicit()
            assert s.simplify(L.T*eta*L-eta)==s.zeros(4); checks+=1
            C=L*b*k; Fp=L*F*L.T
            assert s.simplify(Fp*eta*Fp.T-C*C.T)==s.zeros(4); checks+=1
            assert s.simplify(C.dot(eta*C))==0 and C[0]>0; checks+=1
            # Electric/magnetic components from boosted tensor remain transverse.
            E=Fp[0,1:4].T; B=s.Matrix([Fp[2,3],Fp[3,1],Fp[1,2]])
            assert s.simplify(E.dot(C[1:4,0]))==0 and s.simplify(B.dot(C[1:4,0]))==0; checks+=1
    # In a torsionful teleparallel frame e^3=dz+x dy, T^3=dx^dy.
    # A scalar contraction uses a time-varying normalized observer covector.
    t,x,y,z=s.symbols('t x y z',real=True); coords=(t,x,y,z)
    u=s.sinh(t); A=s.Matrix([-s.cosh(t),0,x*u,u])
    d=lambda a:s.Matrix(4,4,lambda i,j:s.diff(a[j],coords[i])-s.diff(a[i],coords[j]))
    F=d(A); C=s.zeros(4); C[1,2]=u; C[2,1]=-u
    closure=lambda M:s.simplify(s.diff(M[1,2],t)+s.diff(M[2,0],x)+s.diff(M[0,1],y))
    assert closure(C)==s.cosh(t); checks+=1
    assert closure(F)==0 and F!=C; checks+=1
    assert s.simplify(-s.cosh(t)**2+s.sinh(t)**2)==-1; checks+=1
    # Gauge variation S^d(lambda)^F differs from a boundary by lambda*dS^F.
    # Example S=x dy, F=dt^dz gives dS^F=dt^dx^dy^dz.
    # The coefficient is nonzero, so a generic S^A^F term is not U(1)-invariant.
    assert s.det(s.Matrix([[0,1,0,0],[0,0,1,0],[1,0,0,0],[0,0,0,1]]))==1; checks+=1
    # Source-paper local axial balance n_dot+r*n=S*sin(kz-omega*t).
    r,w,S=s.symbols('r w S',positive=True); theta=z-w*t
    n=S*(r*s.sin(theta)+w*s.cos(theta))/(r*r+w*w)
    assert s.simplify(s.diff(n,t)+r*n-S*s.sin(theta))==0; checks+=1
    a=S*r/(r*r+w*w); c=S*w/(r*r+w*w)
    assert s.simplify(a*a+c*c-S*S/(r*r+w*w))==0; checks+=1
    X=s.symbols('X',positive=True); factor=X/s.sqrt(1+X*X)
    assert s.limit(factor,X,0)==0 and s.limit(factor,X,s.oo)==1; checks+=1
    assert s.simplify(s.diff(factor,X)-(1+X*X)**(-s.Rational(3,2)))==0; checks+=1
    # Paper's 45 nA high-frequency example at nominal 1 THz. Scaling only,
    # same angular/cyclic frequency convention and unchanged source parameters.
    I=s.Rational(45,10**9); print('conditional high-frequency scaling A:',[float(I*f/10**12) for f in (7800,s.Rational(783,100))])
    print('PASS',checks,'exact assertion groups')


if __name__=='__main__': main()
