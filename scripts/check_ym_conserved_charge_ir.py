"""Exact finite controls for conserved tensor spectral boost and charge averaging.
Not a numerical Wightman spectral reconstruction or a YM gap test.
"""
import json
import sympy as s
from fractions import Fraction as F


def run():
    checks = 0
    eta = s.diag(1, -1, -1, -1)
    # Covariant components transform with the inverse boost.
    for t in [F(1, 4), F(1, 3), F(1, 2), F(1), F(2), F(3), F(4)]:
        t = s.Rational(t.numerator, t.denominator)
        c, b = (t + 1/t)/2, (t - 1/t)/2
        L = s.Matrix([[c,0,0,b],[0,1,0,0],[0,0,1,0],[b,0,0,c]])
        A = L.inv()
        assert L.T*eta*L == eta; checks += 1
        for mass in range(1,5):
            p = L*s.Matrix([mass,0,0,0])
            for i in range(1,4):
                for j in range(i,4):
                    T = s.zeros(4); T[i,j] = T[j,i] = 1
                    V = A.T*T*A
                    assert p.T*V == s.zeros(1,4); checks += 1
                    assert V[0,0] == b*b*T[3,3]; checks += 1
            # Positive rest spin-0/spin-2 covariance weights.
            for a,d in [(1,0),(0,1),(2,3),(3,2)]:
                P = lambda i,j,k,l: s.Rational(a,3)*int(i==j)*int(k==l)+d*((s.Rational(1,2)*(int(i==k)*int(j==l)+int(i==l)*int(j==k)))-s.Rational(1,3)*int(i==j)*int(k==l))
                assert b**4*P(3,3,3,3) == (p[3]/mass)**4*s.Rational(a+2*d,3); checks += 1
        # General conserved null tensor, not only the scalar improvement.
        x,y,z,u,v,w=s.symbols('x y z u v w')
        T=s.Matrix([[x,y,z,-x],[y,u,v,-y],[z,v,w,-z],[-x,-y,-z,x]])
        p=s.Matrix([1,0,0,1]); q=L*p
        V=A.T*T*A
        assert p.T*T==s.zeros(1,4);checks+=1
        assert s.simplify(V[0,0]-t**2*x)==0;checks+=1
        assert all(s.simplify(z)==0 for z in q.T*V);checks+=1
    # Massless shell scaling and the critical power 6.
    r,u,R=s.symbols('r u R',positive=True)
    assert s.integrate(r**5,(r,0,u))==u**6/6;checks+=1
    assert s.integrate(r**5*s.exp(-2*R*r),(r,0,s.oo))==s.Rational(15,8)/R**6;checks+=1
    for k in range(1,65):
        # Exact finite Gram bound with geometric off-diagonal charge overlaps.
        total=sum((F(1,8)**abs(i-j) for i in range(k) for j in range(k)),F(0))/k**2
        assert total<=F(9,7*k);checks+=1
    return {'checks':checks,'status':'PASS','scope':'rational conserved timelike/null Lorentz boosts, spin weights, massless radial scaling and dyadic average Gram bound'}

if __name__=='__main__':
    print(json.dumps(run(),sort_keys=True))
