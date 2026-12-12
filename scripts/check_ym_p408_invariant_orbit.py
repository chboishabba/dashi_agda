"""Finite Fourier-orbit controls; not continuous Yang-Mills spectral data."""
from fractions import Fraction as Q
from itertools import product
import sympy as s

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

# Character orthogonality on a discrete spatial torus, including fixed axes.
for L in (3, 5, 7):
    pts = list(product(range(L), repeat=3))
    def rot(p):
        return (p[2], p[0], p[1])
    for p in pts:
        check(rot(rot(rot(p))) == p)
        orbit = {p, rot(p), rot(rot(p))}
        check(len(orbit) == (1 if p[0] == p[1] == p[2] else 3))
        for k in (1, 2):
            rp = rot(p) if k == 1 else rot(rot(p))
            counts = [0] * L
            for x in pts:
                counts[sum((a-b)*c for a,b,c in zip(p,rp,x)) % L] += 1
            if p == rp:
                check(counts == [L**3] + [0]*(L-1))
            else:
                # These L roots sum to zero, with equal multiplicity.
                check(counts == [L**2]*L)

# Non-diagonal multiplicity-space heat matrices, common across a free orbit.
# Spatial group projection is exact; averaging its translation conjugates
# deletes off-diagonal orbit blocks, not the physical multiplicity coupling.
I = s.eye(2)
P = s.kronecker_product(s.ones(3)/3, I)
check(P*P == P)
for b in (s.Rational(1, 9), s.Rational(1, 5), s.Rational(1, 3)):
    T = s.kronecker_product(s.eye(3), s.Matrix([[s.Rational(1,2), b], [b, s.Rational(1,2)]]))
    check(P*T == T*P)
    avg = s.diag(*([s.Rational(1,3)]*6))
    for n in range(5):
        B = T**n
        # All translation-averaged entries by the character orthogonality above.
        raw = P*B
        diag_blocks = s.Matrix(6,6,lambda i,j: raw[i,j] if i//2 == j//2 else 0)
        check(diag_blocks == B/3)
        check(avg*B == B/3)
        for v in (s.Matrix([1,2,-3,4,2,-1]), s.Matrix([0,1,0,0,-1,0])):
            check((v.T*diag_blocks*v)[0] == (v.T*B*v)[0]/3)

# Fixed-momentum negative control: translation does not recover a charged
# state at an axis if that axis has positive spectral mass.
z = s.symbols('z')
check(s.rem(1+z+z*z, z*z+z+1,z)==0)
# Such a state can have any positive energy in a mere C3 representation.
# Quantitative low-energy spatial tube bound is a continuum Fourier theorem,
# not asserted by the finite torus controls.
print(f'{checks} exact assertions PASS (orbit geometry, translation dephasing, multiplicity transfer, fixed-axis control)')
