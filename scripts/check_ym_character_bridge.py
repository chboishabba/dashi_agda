"""Exact C3 projections of finite BC5 transfers. Diagnostic, not a Wilson bound."""
from sympy import Matrix, Rational as Q, eye, zeros, sqrt, I, expand

checks = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError("character bridge regression")
    checks += 1


w = (-1+I*sqrt(3))/2
U = Matrix(6, 6, lambda i,j: int(i//3 == j//3 and (i-j)%3 == 1))
Pi = [sum((w**((-k*t)%3)*U**t for t in range(3)), zeros(6)).applyfunc(expand)/3
      for k in range(3)]


def clean(M):
    return M.applyfunc(expand)


def hs(M):
    return expand(sum(x*x.conjugate() for x in M))


def split(M, charge):
    blocks = []
    for i in range(3):
        for j in range(3):
            block = clean(Pi[i]*M*Pi[j])
            if (i-j)%3 == charge:
                blocks.append(block)
            else:
                check(block == zeros(6))
    check(clean(sum(blocks, zeros(6))-M) == zeros(6))
    check(hs(M) == sum(hs(B) for B in blocks))
    return blocks


def test(eps):
    # Different mixing in each orbit, and nonconstant circulant cross-block.
    C = Matrix([[12,2,2,2,1,1], [2,12,2,1,2,1], [2,2,12,1,1,2],
                [2,1,1,10,3,3], [1,2,1,3,10,3], [1,1,2,3,3,10]])/20
    K = (1-eps)*eye(6)+eps*C
    check(K == K.T and K*U == U*K and min(K) > 0)
    check(C.is_positive_definite and K.is_positive_definite and K*Matrix.ones(6,1) == Matrix.ones(6,1))
    A = Matrix(6, 6, lambda i,j: ((7*i+2*j+i*j)%11-4)/Q(13))
    H = K*A*K**2
    check(H != H.T)
    B = clean(sum((w**((-t)%3)*U**t*H*U.T**t for t in range(3)), zeros(6))/3)
    check(clean(U*B*U.T-w*B) == zeros(6))
    split(B, 1)
    split(B.H, 2)
    b, u, v = 2, 1, 3
    T = K**b
    J = clean(B*T-T*B)
    R = clean(T**2*B+B*T**2-2*T*B*T)
    check(clean(J*T-T*J-R) == zeros(6))
    D = clean(K**(u+b//2)*J*K**(v+b//2))
    E = clean(K**u*R*K**v)
    for M in [J, R, D, E]:
        split(M, 1)
    check(0 < hs(E) and 0 < hs(D))
    # K >= (1-eps) I. Therefore all eigenvalues of K^b lie between
    # (1-eps)^b and 1. The ratio is a weighted average of (x-y)^2/(xy).
    ratio = hs(E)/hs(D)
    floor = (1-eps)**b
    check(ratio <= (1-floor)**2/floor)
    return ratio


if __name__ == "__main__":
    check(sum(Pi, zeros(6)) == eye(6))
    for k, P in enumerate(Pi):
        check(clean(P.H-P) == clean(P*P-P) == zeros(6))
        check(clean(U*P-w**k*P) == zeros(6))
    values = [test(Q(1,n)) for n in (2, 10, 100, 1000)]
    check(all(x > y for x, y in zip(values, values[1:])))
    print(f"PASS {checks} exact character bridge checks", [float(x) for x in values])
