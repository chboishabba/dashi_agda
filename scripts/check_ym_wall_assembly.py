"""TG103. Exact finite gauge-class transfer control. See YMClayP408WallAssembly20261213.md."""
from itertools import product
import sympy as s

# Q8 elements encoded as (sign, axis), with axis 0 the scalar.
def mul(x, y):
    a, i = x
    b, j = y
    return (a*b*(-1 if i and j and (i == j or j != i % 3 + 1) else 1), i ^ j)


def inv(x):
    return (x[0] if not x[1] else -x[0], x[1])


def real(x):
    return x[0] if not x[1] else 0


group = list(product((1, -1), range(4)))
classes = sorted({tuple(sorted({mul(mul(g, x), inv(g)) for g in group}))
                  for x in group})
assert len(classes) == 5 and mul((1, 1), (1, 2)) == (1, 3)
assert mul((1, 2), (1, 1)) == (-1, 3)
K = s.Matrix([[sum(s.Integer(2)**real(mul(inv(c[0]), y)) for y in d)
               for d in classes] for c in classes])
states = list(product(range(5), repeat=2))
L = s.kronecker_product(K, K)
u = s.Matrix([s.Integer(2)**(real(classes[i][0])*real(classes[j][0]))
              for i, j in states])
z = L*u
T = s.diag(*[1/v for v in z])*L*s.diag(*u)
pi = s.Matrix([len(classes[i])*len(classes[j])*u[k]*z[k]
               for k, (i, j) in enumerate(states)])
pi /= sum(pi)
H = s.diag(*pi)
one = s.ones(25, 1)
assert T*one == one and H*T == T.T*H
# Columns form a nonorthonormal physical basis. Keep the Gram matrices.
E = s.Matrix([[int(i == k) for k in range(5)] for i, j in states])
P = E*(E.T*H*E).inv()*E.T*H
X = ((s.eye(25)-one*pi.T)*E)[:, :4]
Y = s.Matrix.hstack(*(s.eye(25)-P).columnspace())
G, F = X.T*H*X, Y.T*H*Y
assert X.T*H*Y == s.zeros(4, 20) and X.row_join(Y).rank() == 24


def positive(M):
    # Exact LDL via successive unpivoted Schur complements.
    assert M == M.T
    while M.rows:
        if M[0, 0] <= 0:
            return False
        M = M[1:, 1:] - M[1:, :1]*M[:1, 1:]/M[0, 0]
    return True


def wall(Tb):
    # Joint weights of the central slice conditional on endpoints and seam.
    # Each retained value contributes a separate diagonal block.
    prediction = s.zeros(25)
    for i in range(5):
        ix = list(range(5*i, 5*i+5))
        block = s.zeros(5)
        for l, r in product(range(25), repeat=2):
            v = s.Matrix([pi[c]*Tb[c, l]*Tb[c, r] for c in ix])
            block += v*v.T/sum(v)
        prediction[5*i:5*i+5, 5*i:5*i+5] = block
    return prediction


# Two temporal faces of the deleted factor, beta=log 2.
r = s.Rational(64, 289)  # sech^2(2 log 2)
for b in (1, 2):
    Tb = T**b
    J = Tb.T*H*Tb
    R = wall(Tb)
    W = H-R
    # One-sided predictor given past and retained central coordinate.
    O = s.zeros(25)
    for i, l in product(range(5), range(25)):
        v = s.Matrix([pi[c]*Tb[c, l] if states[c][0] == i else 0 for c in range(25)])
        O += v*v.T/sum(v)
    W1, U = H-O, O-J
    assert (R-O)*X == s.zeros(25, 4) and W1 == W+(R-O)
    assert positive(Y.T*(W1-s.Rational(16, 25)*H)*Y)
    assert positive(Y.T*(R-O)*Y)
    assert W*X == s.zeros(25, 4) and U*one == s.zeros(25, 1)
    assert positive(Y.T*W*Y-r*F)
    V = Y.T*W1*Y
    rho = s.Rational(16, 25)
    C, B, N = X.T*U*X, X.T*U*Y, Y.T*U*Y
    assert B != s.zeros(4, 20)
    D = V+N
    assert D == Y.T*(H-J)*Y
    gamma = s.Rational(3, 4)
    assert positive(C-gamma*G)
    assert positive(H-J-rho*gamma*(H-pi*pi.T)+pi*pi.T)
    assert positive(G-C) and positive(F-D)
    for eta in (s.S.Zero, rho/2, 3*rho/4):
        Z = -(D-eta*F).inv()*B.T
        S = C-eta*G+B*Z
        lift = X+Y*Z
        assert lift.T*((1-eta)*H-J)*lift == S
        assert Y.T*((1-eta)*H-J)*lift == s.zeros(20, 4)
        assert positive(S) and positive(S+eta*G-(rho-eta)/(1-eta)*C)
        assert positive(C-eta*G-S)
        if not eta:
            Z0, S0 = Z, S
        else:
            assert S0-S == eta*(G+Z0.T*F*Z)
        trial = Z/2
        residual = B.T+(D-eta*F)*trial
        candidate = X+Y*trial
        bound = candidate.T*((1-eta)*H-J)*candidate-residual.T*F.inv()*residual/(rho-eta)
        assert positive(S-bound)
    print('PASS Q8 coupled class transfer, b =', b, '4 retained + 20 residual')
# Sharp compression comparison. Both PSD constraints saturate simultaneously.
for c, d in product(range(1, 10), repeat=2):
    g, t = s.Rational(c, 10), s.Rational(d, 10)
    M = s.Matrix([[g, s.sqrt(g*(1-g)*(1-t))],
                  [s.sqrt(g*(1-g)*(1-t)), 1-g+g*t]])
    assert (M-s.diag(0, t)).det() == (s.eye(2)-M).det() == 0
    assert (M-g*t*s.eye(2)).det() == 0 and M.trace() == 1+g*t
# Saturation of the oscillation bound by the binary interaction.
binary = s.Matrix([[16, 1], [1, 16]])/17
assert (s.eye(2)-binary**2)*s.Matrix([1, -1]) == r*s.Matrix([1, -1])
# Local positivity alone cannot force a common retained margin.
for n in (10, 100, 1000):
    A = s.diag(s.Rational(1, n), 1)
    assert A[1, 1] >= r and not positive(A-r/2*s.eye(2))
print('PASS sharp binary guard and collapsing retained controls')
# Two independent interiors at fixed wall. A mixed excitation survives.
for w in (1, 2, 3):
    a = s.Matrix([w, 1])/(w+1)
    b = s.Matrix([1, w, 2])/(w+3)
    mass = s.diag(*s.kronecker_product(a, b))
    L1 = s.kronecker_product(s.ones(2, 1)*a.T, s.eye(3))
    L2 = s.kronecker_product(s.eye(2), s.ones(3, 1)*b.T)
    I = s.eye(6)
    pieces = [(I-L1)*L2, L1*(I-L2), (I-L1)*(I-L2)]
    assert all(x.T*mass*y == s.zeros(6) for x, y in product(pieces, repeat=2) if x != y)
    assert sum((x.T*mass*x for x in pieces), s.zeros(6)) == mass*(I-L1*L2)
    assert pieces[-1].rank() == 2
print('PASS mixed interior orthogonal assembly')
