"""W12.5 fixed-angular harmonic/material wall normal form, exact algebra.
Local regularity chart conditional on physical gauge/equation reconstruction.
"""
import sympy as s


def run():
    z=s.Symbol('z',positive=True)
    # Generic coupled analytic divided normal-flux chart with 3 material
    # components and two representative nonsingular metric components.
    n,m=3,2
    A=s.diag(2,3,5);B=s.Matrix([[1,2,0],[0,1,3],[2,0,1]])
    C=s.Matrix([[1,0],[2,1],[0,3]])
    D=s.Matrix([[0,1],[1,2],[3,0]])
    E=s.Matrix([[1,2,3],[0,2,1]])
    F=s.Matrix([[2,0,1],[1,3,0]])
    # x=(xi,P,g,g'), xi'=A^-1(P-Bxi-Cg-Dg')
    N=n+n+m+m;R=s.diag(*([0]*n+[-1]*n+[0]*(2*m)))
    M=s.zeros(N);M[:n,:n]=-A.inv()*B;M[:n,n:2*n]=A.inv()
    M[:n,2*n:2*n+m]=-A.inv()*C;M[:n,2*n+m:]=-A.inv()*D
    M[n:2*n,:n]=s.eye(n);M[n:2*n,n:2*n]=2*s.eye(n)
    M[2*n:2*n+m,2*n+m:]=s.eye(m)
    M[2*n+m:,:n]=E;M[2*n+m:,n:2*n]=F
    # z X'=R X+z M X. Regular branch has P(0)=0.
    X0=s.Matrix([1,2,-1,0,0,0,2,3,1,-1]);assert R*X0==s.zeros(N,1)
    X=[X0]
    for j in range(1,9):X.append((j*s.eye(N)-R).inv()*M*X[-1])
    assert all((j*s.eye(N)-R)*X[j]==M*X[j-1] for j in range(1,len(X)))
    assert X[1][n:2*n,0]==X0[:n,0]/2
    # A Laurent singular branch starts with P=v/z; resonance at exponent 0
    # produces xi log(z), whose coefficient A^-1 v cannot be zero.
    v=s.Matrix(s.symbols('v:3'));c=s.zeros(N,1);c[n:2*n,0]=v
    assert R*c==-c
    projection=s.eye(N)+R
    assert (projection*M*c)[:n,0]==A.inv()*v
    assert A.det()!=0
    print('PASS regular recurrence, three singular flux residues, invertible displacement log coefficient',flush=True)
    # Eulerian stress across a moved zero-stress wall: derivative of
    # Heaviside contributes zero at first order; second variation of a
    # global continuous metric density must retain the actual path jet.
    a,b=s.symbols('a b',real=True);e=s.Symbol('e',real=True)
    # integrate a simple weight on moved collar in Eulerian vs pullback.
    x=s.Symbol('x',real=True)
    direct=s.integrate((x-e*a)*(1+e*b),(x,e*a,1+e*a))
    fixed=s.integrate(x*(1+e*b),(x,0,1))
    assert s.expand(direct-fixed)==0
    print('PASS simple-weight moved support pullback, no independent interface term in this fixture',flush=True)

if __name__=='__main__':run()
