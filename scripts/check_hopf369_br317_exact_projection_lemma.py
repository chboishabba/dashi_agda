"""BR317 exact rational finite energy-orthogonal divergence projection.
Small symbolic source certificate for general linear-algebra identity;
not native Agda, arbitrary-size kernel proof or physical exterior.
"""
import sympy as s

def run():
    a,b,c,d,g1,g2,g3=s.symbols('a b c d g1 g2 g3',positive=True)
    C=s.Matrix([[a,b,0],[0,c,d]])
    G=s.diag(g1,g2,g3)
    J=G.inv();A=C*J*C.T
    det=s.factor(A.det())
    assert det!=0
    inverse=A.adjugate()/det
    P=s.eye(3)-J*C.T*inverse*C
    zero=lambda M: M.applyfunc(s.factor)==s.zeros(*M.shape)
    assert zero(C*P)
    assert zero(P*P-P)
    assert zero(G*P-(G*P).T)
    z=s.Matrix([-b/a,1,-c/d])
    assert C*z==s.zeros(2,1)
    v=s.Matrix(s.symbols('v0:3'))
    assert zero(z.T*G*(P*v-v))
    assert zero(P*z-z)
    # Wrong sign doubles constraint rather than cancelling it.
    wrong=s.eye(3)+J*C.T*inverse*C
    assert zero(C*wrong-2*C)
    assert s.factor(det-(a*a*c*c/(g1*g2)+
                         a*a*d*d/(g1*g3)+b*b*d*d/(g2*g3)))==0
    print('BR317 exact rational rank-two/three-column projector, positive determinant',det,flush=True)
    print('BR317 exact C P=0, P²=P, G-self-adjoint, zero-source work, wrong-sign countercheck PASS',flush=True)

if __name__=='__main__':run()
