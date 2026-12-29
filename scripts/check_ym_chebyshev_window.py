"""P.55 exact finite controls for fixed-window Chebyshev witnesses.

Synthetic spectral atoms only; not a Wilson integration or gap certificate.
"""
from fractions import Fraction as F
from itertools import product


def cheb(n, z):
    a, b = F(1), z
    if n == 0:
        return a
    for _ in range(1, n):
        a, b = b, 2*z*b-a
    return b


def coefficients(n, q):
    """Ascending coefficients of T_n(2*x/q-1)."""
    a, b = [F(1)], [F(-1), 2/q]
    if n == 0:
        return a
    for _ in range(1, n):
        c = [F(0)]*(len(b)+1)
        for i, v in enumerate(b):
            c[i] -= 2*v
            c[i+1] += 4*v/q
        for i, v in enumerate(a):
            c[i] -= v
        a, b = b, c
    return b


def poly(c, x):
    y = F(0)
    for v in reversed(c):
        y = y*x+v
    return y


def run():
    checks = 0
    def check(ok):
        nonlocal checks
        assert ok
        checks += 1
    for q in (F(1, 3), F(1, 2), F(3, 4), F(9, 10), F(99, 100)):
        for n in range(1, 17):
            c = coefficients(n, q)
            check(sum(map(abs,c)) <= (3+4/q)**n)
            check(c[-1] == F(2**(2*n-1))/q**n)
            signs = [1 if v >= 0 else -1 for v in c]
            check(sum(u*v*si*sj for u,si in zip(c,signs) for v,sj in zip(c,signs)) == sum(map(abs,c))**2)
            prev = F(1)
            for i in range(41):
                x = q*F(i, 40)
                y = poly(c, x)
                check(y == cheb(n, 2*x/q-1))
                check(abs(y) <= 1)
            for i in range(21):
                x = q+(1-q)*F(i,20)
                y = poly(c,x)
                check(y >= prev)
                check(y == cheb(n,2*x/q-1))
                prev=y
    # Finite original-period scalar spectral algebra. x is q_pair^k,
    # threshold x0 corresponds to E=m; x>=xdelta is the target soft band.
    # Use actual integer slots t0+b+j*k and the exact P.51 mirror term.
    for L, n, k, d, r in product((37, 53, 71), range(1,5), (1,2), (1,2), (1,3)):
        t0,b=3,2
        W=b+n*k
        if L <= 2*(t0+2*W+r)+d:
            continue
        for x0,xd in ((F(1,2),F(3,4)), (F(4,5),F(9,10))):
            c=coefficients(n,x0**k)
            atoms=((F(1,4),F(1)),(F(1,2),F(2)),(F(3,4),F(1,5)),(F(9,10),F(1,100)),(F(1),F(3)))
            rho=x0**r
            def K(t):
                return sum(A*(q**t+q**(L-t)) for q,A in atoms)
            def J(t):
                return K(t)-K(t+d)
            def form(shift):
                return sum(u*v*J(t0+2*b+(i+j)*k+shift) for i,u in enumerate(c) for j,v in enumerate(c))
            def U(shift):
                return sum(A*q**(t0+2*b+shift)*(1-q**d)*poly(c,q**k)**2 for q,A in atoms)
            def M(shift):
                return sum(A*q**(L-t0-d-2*b-shift)*(1-q**d)*poly(c,q**(-k))**2 for q,A in atoms)
            D=form(r)-rho*form(0)
            Ddirect=U(r)-rho*U(0)
            check(form(0)==U(0)-M(0))
            check(form(r)==U(r)-M(r))
            check(0<=Ddirect-D<=M(r))
            mirror=K(t0)*F(d,L-2*t0-2*W-r)*sum(map(abs,c))**2
            check(M(r)<=mirror)
            # Actual direct decrement reference mass (static atom contributes zero).
            soft=sum(A*q**t0*(1-q**d) for q,A in atoms if q>=xd and q<1)
            gain=cheb(n,2*(xd/x0)**k-1)
            denom=(xd**r-rho)*xd**(2*b)*gain**2
            hard=sum(A*q**t0*(1-q**d) for q,A in atoms if q<x0)
            check(denom*soft <= Ddirect+rho*hard)
            check(denom*soft <= D+mirror+rho*K(t0))
            check(denom>0)
    # Exact extremizer: an atom at x=1 gives zero decrement; tiny slow atom
    # eventually gives a positive defect despite a dominant hard component.
    q=F(1,2); soft=F(9,10); eps=F(1,10**8)
    defects=[]
    for n in range(1,25):
        defects.append((F(1,5)-q)*cheb(n,2*F(1,5)/q-1)**2 + eps*(soft-q)*cheb(n,2*soft/q-1)**2)
    check(defects[0]<0)
    check(defects[-1]>0)
    print(f'{checks} exact assertions PASS')


if __name__=='__main__':
    run()
