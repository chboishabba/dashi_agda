"""DASHI integration of classical binary forms, Bombieri metric, confluent Vandermonde.
Pasten, Laniewski-Muller arXiv:2610.26490, Bost slope methodology retained.
No ABC proof; exact single-point and six-chart auxiliary determinant audit.
"""
from math import gcd, comb, prod
from fractions import Fraction as F
from itertools import combinations
import sympy as s

def jets(P,V,D,m):
    a,b=P; u,v=V
    return [[sum(comb(D-j,r)*comb(j,k-r)*a**(D-j-r)*u**r*b**(j-k+r)*v**(k-r)
                 for r in range(max(0,k-j),min(k,D-j)+1))
             for j in range(D+1)] for k in range(m)]

def companion(P):
    a,b=P; x,y,g=map(int,s.gcdex(a,b)); assert g==1
    return (-y,x)

def bracket(P,Q):return P[0]*Q[1]-P[1]*Q[0]

def rad(n):return prod(s.factorint(n))

def main():
    a,b=s.symbols('a b'); c=a+b; H2=a*a+a*b+b*b
    points=[(a,c),(b,c),(c,a),(c,b),(-a,b),(-b,a)]
    fac=(a*b*c*(a-b)*(a+2*b)*(2*a+b))**3*H2**6
    assert s.expand(prod(bracket(P,Q) for P,Q in combinations(points,2))-fac)==0
    single=multi=0
    for a,b in [(1,2),(1,8),(3,5),(5,27),(32,49),(67,79)]:
        c=a+b; R=rad(a*b*c); W=a*b*c//R
        # Integer D_a,D_b with determinant W, divisible by a/rad(a), b/rad(b), c/rad(c).
        ra=rad(a); x=F((-c*pow(R//ra,-1,ra))%ra,ra) if ra>1 else F(0)
        y=x+F(c,R); z=x+F(b,R)
        assert a*x+b*y==c*z
        assert all(t.denominator==1 for t in (a*x,b*y,c*z))
        V=(int(a*x),int(b*y)); P=(a,b); assert bracket(P,V)==W
        H2=a*a+a*b+b*b
        for D in range(1,9):
            J=s.Matrix(jets(P,V,D,D+1))
            assert J.det()==W**(D*(D+1)//2)
            # Quotient evaluation image gcd: values of monomials in Q at primitive P.
            # Actual L^k times monomial basis computed in integer polynomial coefficients.
            for k in range(D+1):
                values=[]
                for j in range(D-k+1):
                    coeff=[0]*(D+1)
                    for r in range(k+1): coeff[j+r]=comb(k,r)*(-b)**(k-r)*a**r
                    result=J*s.Matrix(coeff)
                    assert all(t==0 for t in result[:k])
                    assert result[k]==W**k*a**(D-k-j)*b**j
                    values.append(int(result[k]))
                assert gcd(*values)==W**k
            squares=[F(4,3)**k*F(H2)**(2*k-D)/comb(D,k) for k in range(D+1)]
            assert prod(squares)==F(4,3)**(D*(D+1)//2)/prod(comb(D,k) for k in range(D+1))
            single+=1
        pts=[(a,c),(b,c),(c,a),(c,b),(-a,b),(-b,a)]
        delta=prod(bracket(P,Q) for P,Q in combinations(pts,2))
        for m in (1,2,3):
            D=6*m-1
            J=s.Matrix([row for P in pts for row in jets(P,companion(P),D,m)])
            assert abs(J.det())==abs(delta)**(m*m)
            multi+=1
    print('SymPy',s.__version__,'single-point filtration tests',single,'six-chart confluent determinant tests',multi,'symbolic six-chart discriminant PASS')
if __name__=='__main__':main()
