"""CP093/T17 actual selected Hodge block: integral splitting, nullhomotopy,
finite-coefficient target producer, W-boundary. Not a syntomic computation.
Source: Jose Brox programme T17.1-5 and CP093-P1/P2 (2026-12-14).
"""
from sympy import Matrix, symbols, diag, simplify, zeros


def symbolic():
    z, t, k, b, d, u, w, e, f, m, R = symbols('z t k b d u w e f m R')
    # h=z*t, G=k*h, Z^h=b, Z^G=b*d; b|k, so k=b*u.
    k = b*u
    def block(g_over_z, power):
        d0 = Matrix([power, -g_over_z*power])
        d1 = Matrix([[z*g_over_z, z]])
        S = Matrix([[1, 0], [-g_over_z, 1]])
        assert d1*d0 == zeros(1,1)
        assert S.inv()*d0 == Matrix([power, 0])
        assert d1*S == Matrix([[0,z]])
        return S
    SG, Sh = block(k*t,b*d), block(t,b)
    assert Sh.inv()*diag(k,1)*SG == diag(k,1)
    # [bd] -> [b], degree -1 and 0 maps; homotopy u.
    assert b*u == k and u*b*d == k*d
    # Fiber coordinates (x,t') -> (x,u*x-t').
    T = Matrix([[1,0],[u,-1]])
    assert T*Matrix([b*d,k*d]) == Matrix([b*d,0])
    assert Matrix([[k,-b]])*T.inv() == Matrix([[0,b]])
    # c=b*w, finite target raw coefficient w*e. A W relation is
    # d q_W = M dlog W - dlog U, M=c*f; modulo c its image
    # on w*raw is -w*dlog U, with raw differential c.
    c=b*w; M=c*m
    assert b*w == c
    assert M*w == c*m*w
    # Tensor C=[M] in degrees 0,1 with P_h=[b] in -1,0.
    D0=Matrix([b,M]); D1=Matrix([[M,-b]])
    assert D1*D0 == zeros(1,1)
    assert D1*Matrix([0,w*e]) == Matrix([-c*e])
    # H^1 boundary ideal (M,b)=(b) as M=b*w*m.
    assert D1*Matrix([1,w*m]) == zeros(1,1)
    # Actual W chart base derivatives (j=1), with dlog U=(e,f,0).
    # M*dlog W - dlog U is the q_W derivative. Modulo c,
    # multiplying the q_W/raw primitive by w produces the target
    # form/raw vector with an explicit c-multiple error in BOTH blocks.
    D=Matrix([[M,0,-e],[0,M*R,-f],[0,0,M]])
    primitive=Matrix([0,0,-w])
    desired=Matrix([w*e,w*f,0])
    assert D*primitive-desired == Matrix([0,0,-c*m*w])
    assert b*primitive == Matrix([0,0,-c])


def depths():
    cases = coordinates = contacts = 0
    for n in range(3,7):
        M=5**n
        for N2 in range(1,n-1):
            for N1 in range(N2+1,n):
                G,h=5**(n-N2),5**(n-N1)
                s=N1-N2; L2=5**N2
                for v in sorted({1,2,5,L2-1,L2}):
                    if not 1<=v<=L2: continue
                    A,B=G*v,h*v
                    assert A<=M<=M*N2 and B<=M//5
                    assert M*s>=B and M*(n-N1)>=v
                    assert M*(n-N2)>=v
                    # Both over-B dlog V and absolute dr when v is a unit.
                    for offset in ([v,v-1] if v%5 else [v]):
                        assert 0<=offset<B<=M
                        # c=L1. Canonical source part has depth MN2+offset,
                        # hence is a boundary of [Z^G].
                        assert M*N2+offset>=A
                        # Target raw has depth MN1-B+offset; d multiplies by Z^h.
                        raw=M*N1-B+offset
                        assert 0<=raw<M*N1 and raw+B>=M*N1
                        # Integral Bockstein has depth offset, order exactly five.
                        assert offset<B<=offset+M
                        # W primitive: extra M*dlog W term killed mod c;
                        # relative raw boundary killed mod c.
                        assert raw+M*n>=M*N1 and raw+B>=M*N1
                        coordinates+=1
                    for N in range(s,n+1):
                        C=M*N
                        assert C>=B and 0<=C-B+v<C
                        cases+=1
                    contacts+=1
    return contacts,cases,coordinates

if __name__=='__main__':
    symbolic()
    a,b,c=depths()
    print(f'PASS symbolic chain identities; {a} low-contact charts; {b} coefficient depths; {c} target/W coordinate checks')
