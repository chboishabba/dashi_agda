from fractions import Fraction as Q
from itertools import product
from math import factorial

checks = 0

def check(p):
    global checks
    assert p
    checks += 1


def mul(A, B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]

# Exact shifted path-power domination, including frustrated signed connections,
# variable diagonal errors, and principal-ball agreement before exit.
for n in range(1, 7):
    for signs in product((-1, 1), repeat=n-1):
        A = [[Q(0) for _ in range(n)] for _ in range(n)]
        K = [[Q(0) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            A[i][i] = Q(3) + Q((-1)**i, 4)
            K[i][i] = Q(13, 4)
        for i, sign in enumerate(signs):
            A[i][i+1] = A[i+1][i] = Q(sign) * Q(5, 4)
            K[i][i+1] = K[i+1][i] = Q(5, 4)
        X, Y = eye(n), eye(n)
        for j in range(8):
            for x, y in zip(X, Y):
                for a, b in zip(x, y):
                    check(abs(a) <= b)
            X, Y = mul(X, A), mul(Y, K)
        for root in range(n):
            for radius in range(3):
                ids = list(range(max(0, root-radius), min(n, root+radius+1)))
                C = [[A[i][j] for j in ids] for i in ids]
                X, Y = eye(n), eye(len(ids))
                k = ids.index(root)
                for j in range(radius+1):
                    check(X[root][root] == Y[k][k])
                    X, Y = mul(X, A), mul(Y, C)

# Rational tail and band accounting: t^3/2 on t=4^-j.
for r in range(2, 20):
    x = Q(r, 8)
    total = sum((x**j / factorial(j) for j in range(r, r+24)), Q(0))
    check(total <= Q(2, 2**r))
for j in range(1, 12):
    for k in range(j, 14):
        bad = Q(1, 8**k)
        total = sum((4*(Q(1, 2**i)+bad*4**i) for i in range(j, k+1)), Q(0))
        check(total <= 8*Q(1, 2**j)+6*bad*4**k)

# State separation is not additive conditional-mean reconstruction.
points = list(product((-1, 1), repeat=2))
for axis in (0, 1):
    for value in (-1, 1):
        check(sum(x*y for x,y in points if (x,y)[axis] == value) == 0)
check(sum((x*y)**2 for x,y in points) == 4)
print(f'{checks} exact assertions PASS')
