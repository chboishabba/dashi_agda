#!/usr/bin/env python3
"""Exact finite/algebraic audit for the tetracode/Eisenstein construction of E8.

DASHI executable evidence only: this script is not an Agda/Lean kernel proof.
It uses only Python integers and exhaustively verifies:

* the tetracode has 9 words, 8 nonzero words of Hamming weight 3;
* the norm-3 Eisenstein Construction-A shell has 240 vectors;
* the shell splits 24 + 216 by zero/nonzero tetracode residue;
* the explicit 8x8 integer matrix M maps those 240 minimal vectors
  bijectively onto the standard doubled-coordinate E8 root set
  (112 integer-family + 128 half-family roots);
* the Eisenstein Gram spectrum is 1,56,126,56,1 after scaling;
* globally, M^T M = 12 G_E, where G_E is four copies of the Eisenstein
  doubled bilinear Gram [[2,-1],[-1,2]].  Thus x=Mv/6 is a scaled isometry
  of the full ambient real quadratic spaces, not merely the root shell.
"""

from collections import Counter
from itertools import product

G1 = (0, 1, 1, 1)
G2 = (1, 0, 1, 2)

M = (
    (0, 0, 0, 0, 3, 0, 3, 0),
    (0, 0, -2, -2, 1, -2, 1, -2),
    (0, 0, -2, 4, 1, -2, 1, -2),
    (0, 0, 4, -2, 1, -2, 1, -2),
    (0, 0, 0, 0, 3, 0, -3, 0),
    (-2, -2, 0, 0, 1, -2, -1, 2),
    (-2, 4, 0, 0, 1, -2, -1, 2),
    (4, -2, 0, 0, 1, -2, -1, 2),
)


def tetracode():
    return {
        tuple((u * G1[i] + v * G2[i]) % 3 for i in range(4))
        for u, v in product(range(3), repeat=2)
    }


def eisenstein_norm(z):
    a, b = z
    return a * a - a * b + b * b


def eisenstein_residue(z):
    a, b = z
    return (a + b) % 3


def eisenstein_bilinear(u, v):
    # 2 Re(sum z_i conj(w_i)) for omega^2 + omega + 1 = 0.
    return sum(
        2 * a * c - a * d - b * c + 2 * b * d
        for (a, b), (c, d) in zip(u, v)
    )


def minimal_tetracode_vectors(code):
    # Norm 3 forces |a|,|b| <= 2, so this finite box is exhaustive.
    vals = tuple(product(range(-2, 3), repeat=2))
    out = []
    for z in product(vals, repeat=4):
        if sum(eisenstein_norm(q) for q in z) != 3:
            continue
        if tuple(eisenstein_residue(q) for q in z) in code:
            out.append(z)
    return out


def standard_doubled_e8_roots():
    roots = set()
    for i in range(8):
        for j in range(i + 1, 8):
            for si, sj in product((-2, 2), repeat=2):
                x = [0] * 8
                x[i], x[j] = si, sj
                roots.add(tuple(x))
    for signs in product((-1, 1), repeat=8):
        if sum(s < 0 for s in signs) % 2 == 0:
            roots.add(tuple(signs))
    return roots


def flatten(z):
    return tuple(q for pair in z for q in pair)


def matvec(matrix, vector):
    return tuple(sum(a * b for a, b in zip(row, vector)) for row in matrix)


def transpose(matrix):
    return tuple(zip(*matrix))


def matmul(left, right):
    rt = transpose(right)
    return tuple(tuple(sum(a * b for a, b in zip(row, col)) for col in rt) for row in left)


def scaled_eisenstein_gram():
    g = [[0] * 8 for _ in range(8)]
    for k in range(4):
        g[2 * k][2 * k] = 24
        g[2 * k][2 * k + 1] = -12
        g[2 * k + 1][2 * k] = -12
        g[2 * k + 1][2 * k + 1] = 24
    return tuple(tuple(row) for row in g)


def explicit_standard_root(z):
    # x = Mv/6 in standard E8 coordinates. Return doubled coordinates 2x=Mv/3.
    mv = matvec(M, flatten(z))
    assert all(q % 3 == 0 for q in mv)
    return tuple(q // 3 for q in mv)



def full_lattice_transport():
    """Extend the original known-source E8 map from shell to full lattice."""
    from sympy import Matrix, eye, diag, ZZ
    from sympy.matrices.normalforms import hermite_normal_form
    from sympy.polys.matrices import DomainMatrix
    E = eye(8)
    generators = []
    # Kernel of the four residue maps (a,b) -> a+b mod 3.
    for i in range(4):
        generators.extend([E[:,2*i]-E[:,2*i+1], 3*E[:,2*i]])
    # Lift the actual two tetracode generators.
    for code in (G1,G2):
        generators.append(Matrix([v for x in code for v in (x,0)]))
    H = hermite_normal_form(Matrix.hstack(*generators))
    assert H.det() == 9
    W = Matrix(M)*H/3  # doubled standard coordinates
    assert all(x.is_Integer for x in W)
    W = DomainMatrix.from_Matrix(W).convert_to(ZZ).to_Matrix()
    # Twice D8 plus the all-ones doubled half-shift.
    target = Matrix.hstack(*[2*(E[:,i]-E[:,7]) for i in range(7)],
                           4*E[:,7], Matrix([1]*8))
    K = hermite_normal_form(target)
    assert abs(W.det()) == 256 and hermite_normal_form(W) == K
    U, V = K.inv()*W, W.inv()*K
    assert all(x.is_Integer for x in U) and all(x.is_Integer for x in V)
    assert U*V == E and V*U == E
    assert Matrix(M).T*Matrix(M) == 12*diag(*[Matrix([[2,-1],[-1,2]])]*4)
    assert U.T*(K.T*K/4)*U == W.T*W/4
    assert (W.T*W/4).det() == 1
    print("full E8 lattice transport = HNF equality, integer inverse maps, Gram congruence")
    print("source index = 9, doubled covolume = 256, actual Gram determinant = 1")

def direct_lattice_transport():
    """Systematic tetracode chart; HNF is a reference only, not an input."""
    from itertools import product
    from random import Random
    from sympy import Matrix, eye, ZZ
    from sympy.matrices.normalforms import hermite_normal_form
    from sympy.polys.matrices import DomainMatrix
    import json
    def source(c):
        a,b,d,e,f,g,h,i=c
        return (a,b,d,e,a+b+d+e-f+3*h,f,2*(a+b)+d+e-g+3*i,g)
    def source_member(x):
        a,b,c,d,e,f,g,h=x
        return (e+f-a-b-c-d)%3==0 and (g+h-2*(a+b)-c-d)%3==0
    def source_read(x):
        if not source_member(x): raise ValueError('source congruences')
        a,b,c,d,e,f,g,h=x
        return (a,b,c,d,f,h,(e+f-a-b-c-d)//3,(g+h-2*(a+b)-c-d)//3)
    def target(z):
        return (4*z[0]+2*sum(z[1:7])+z[7],*(2*z[j]+z[7] for j in range(1,7)),z[7])
    def target_member(y):
        return all((v-y[7])%2==0 for v in y) and sum(y)%4==0
    def target_read(y):
        if not target_member(y): raise ValueError('target congruences')
        return ((y[0]-sum(y[1:7])+5*y[7])//4, *((y[j]-y[7])//2 for j in range(1,7)), y[7])
    def forward(c):
        a,b,d,e,f,g,h,i=c
        return (2*a-b+g,b-g+i,b+e-g+i,b+d-g+i,-a+h-i,-a,-a+b,a-b-f+g+h-i)
    def backward(z):
        a,b,c,d,e,f,g,h=z
        return (-f,-f+g,-b+d,-b+c,a+e-h,a+f+g,a+b+e+f,a+b+2*f)
    def q_source(x):
        return sum(x[j]**2-x[j]*x[j+1]+x[j+1]**2 for j in range(0,8,2))
    def q_target(y): return sum(v*v for v in y)
    E=eye(8)
    def matrix(fn): return Matrix.hstack(*(Matrix(fn(tuple(int(v) for v in E[:,j]))) for j in range(8)))
    S,K,U,V=map(matrix,(source,target,forward,backward))
    W=K*U
    assert abs(S.det())==9 and abs(K.det())==256
    assert U*V==V*U==E and abs(U.det())==1
    assert Matrix(M)*S==3*W and W*V==K
    assert hermite_normal_form(DomainMatrix.from_Matrix(W).convert_to(ZZ).to_Matrix())==K
    assert (W.T*W).det()==4**8
    checks=0
    def ck(condition):
        nonlocal checks
        assert condition
        checks+=1
    rng=Random(369)
    fixtures=list(product((-1,0,1),repeat=8))
    fixtures.extend(tuple(rng.randrange(-(1<<127),1<<127) for _ in range(8)) for _ in range(256))
    for c in fixtures:
        x=source(c); z=forward(c); y=target(z)
        ck(source_member(x)); ck(source_read(x)==c)
        ck(target_member(y)); ck(target_read(y)==z)
        ck(backward(z)==c); ck(forward(backward(c))==c)
        ck(tuple(sum(M[j][k]*x[k] for k in range(8)) for j in range(8))==tuple(3*v for v in y))
        ck(3*q_target(y)==8*q_source(x))
        ck(source(source_read(x))==x); ck(target(target_read(y))==y)
        bad=list(x); bad[4]+=1
        try: source_read(bad)
        except ValueError: ck(True)
        else: raise AssertionError('bad source accepted')
        bad=list(y); bad[0]+=2
        try: target_read(bad)
        except ValueError: ck(True)
        else: raise AssertionError('bad target accepted')
    print(json.dumps({'direct_fixtures':len(fixtures),'assertions':checks,'source_index':9,'target_doubled_index':256,'gram_det':1,'native_path':'fixed integer linear maps; no HNF or matrix inverse per point','scope':'known tetracode and E8 charts'}))


def main():
    code = tetracode()
    assert len(code) == 9
    assert Counter(sum(q != 0 for q in c) for c in code) == Counter({3: 8, 0: 1})

    # Global ambient-space isometry identity.
    assert matmul(transpose(M), M) == scaled_eisenstein_gram()

    shell = minimal_tetracode_vectors(code)
    assert len(shell) == 240
    residue_zero = Counter(
        tuple(eisenstein_residue(q) for q in z) == (0, 0, 0, 0)
        for z in shell
    )
    assert residue_zero == Counter({False: 216, True: 24})

    standard = standard_doubled_e8_roots()
    assert len(standard) == 240
    mapped = [explicit_standard_root(z) for z in shell]
    assert len(set(mapped)) == 240
    assert set(mapped) == standard
    assert all(sum(q * q for q in r) == 8 for r in mapped)

    gram = Counter(eisenstein_bilinear(shell[0], z) for z in shell)
    assert gram == Counter({0: 126, 3: 56, -3: 56, 6: 1, -6: 1})

    print("tetracode words          = 9 = 1 + 8 weight-3")
    print("M^T M identity           = 12 * Eisenstein doubled Gram")
    print("minimal Eisenstein shell = 240 = 24 + 216")
    print("standard E8 roots        = 240 = 112 + 128")
    print("explicit M/6 map         = bijection onto standard E8")
    print("Eisenstein Gram spectrum = {+6:1,+3:56,0:126,-3:56,-6:1}")
    full_lattice_transport()
    direct_lattice_transport()
    print("RUN_TERMINAL COMPLETE")


if __name__ == "__main__":
    main()
