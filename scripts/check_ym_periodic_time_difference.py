"""Exact finite controls for separated periodic marked time differences."""
from fractions import Fraction as F
from itertools import product
import sympy as S


def run():
    n = 0
    def check(value):
        nonlocal n
        assert value
        n += 1
    u, v, w, A, h = S.symbols('u v w A h')
    check(S.expand(A*(u+u*v*w-u*v-u*w)-A*u*(1-v)*(1-w)) == 0)
    check(S.expand(v*A*u*(1-v)*(1-w)-A*u*v*(1-v)*(1-h)) == S.expand(A*u*v*(1-v)*(h-w)))
    for L, f, d in product(range(7, 27), range(3), range(1, 7)):
        for t in range(f+1, L-f):
            if 2*t+d >= L or t+d >= L-f:
                continue
            for q in (F(1, 5), F(1, 2), F(4, 5), F(99, 100), F(1)):
                K = lambda s: q**s+q**(L-s)
                D = K(t)-K(t+d)
                check(D == q**t*(1-q**d)*(1-q**(L-2*t-d)))
                check(D >= 0)
                if 2*(t+d)+d < L and t+2*d < L-f:
                    check(K(t+d)-K(t+2*d) <= q**d*D)
                if q < 1:
                    for t0 in range(f+1, t+1):
                        check(D >= q**(t-t0)*(1-q**d)*(1-q**(L-2*t-d))*q**t0)
    # Literal doubled finite transfer and D = A tensor P^f - P^f tensor A.
    for L, f, d in ((13, 2, 3), (17, 3, 4), (19, 2, 5), (23, 4, 3)):
        base = (F(1), F(3, 5), F(0))
        idx = sorted(product(range(3), repeat=2), key=lambda ij: -base[ij[0]]*base[ij[1]])
        lam = [base[i]*base[j] for i,j in idx]
        def A(i,j):
            return F((i+2)*(j+3)), F(i-2*j)
        def weight(i,j,k,l):
            a = base[j]**f if j == l else 0
            b = base[i]**f if i == k else 0
            return sum((a*x-b*y)**2 for x,y in zip(A(i,k),A(j,l)))
        weights = [[weight(*ij,*kl) for kl in idx] for ij in idx]
        Z = sum(x**L for x in lam)
        def C(t):
            assert f < t < L-f
            return sum(lam[i]**(L-f-t)*lam[j]**(t-f)*weights[i][j]
                       for i,j in product(range(len(lam)), repeat=2))/(2*Z)
        def K(t):
            return (C(t)+C(L-t))/2
        pairs = [(i,j) for i,j in product(range(len(lam)), repeat=2) if lam[i]>lam[j]>0]
        def q(i,j):
            return lam[j]/lam[i]
        def coeff(i,j):
            return lam[i]**L*(weights[i][j]+weights[j][i])/(4*Z*(lam[i]*lam[j])**f)
        def atom(t,i,j):
            r = q(i,j)
            return coeff(i,j)*r**t*(1-r**d)*(1-r**(L-2*t-d))
        for t in range(f+1, L-f):
            if 2*t+d >= L or t+d >= L-f:
                continue
            D = K(t)-K(t+d)
            check(D == sum(atom(t,i,j) for i,j in pairs))
            qlo, qhi = F(1,2), F(4,5)
            band = [(i,j) for i,j in pairs if qlo <= q(i,j) <= qhi]
            for t0 in range(f+1,t+1):
                mass = sum((lam[i]**(L-f-t0)*lam[j]**(t0-f)*weights[i][j]+lam[j]**(L-f-t0)*lam[i]**(t0-f)*weights[j][i])/(2*Z) for i,j in band)
                check(mass*qlo**(t-t0)*(1-qhi**d)*(1-qhi**(L-2*t-d)) <= 2*D)
                # Reverse split: near-static, middle band, and fast tail.
                mid = sum(coeff(i,j)*(q(i,j)**t0+q(i,j)**(L-t0)) for i,j in band)
                check(D <= (1-qhi**d)*K(t0)+mid+qlo**(t-t0)*(K(t0)-K(t0+d)))
    # A small slow component can evade an early effective-rate test.
    eps, slow, fast = F(1,10000), F(9,10), F(1,5)
    C = lambda n: eps*slow**n+fast**n
    check(C(1)/C(0) < F(1,4))
    check(C(20)/C(19) > F(4,5))
    print(f'{n} exact assertions PASS')


if __name__ == '__main__':
    run()
