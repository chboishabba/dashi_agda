"""Exact finite transfer tests for BC5 relative pad and score insertion.
No continuum Wilson integration or physical gap claim.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as S


def run():
    count = 0
    def ck(ok):
        nonlocal count
        assert bool(ok), count
        count += 1

    def tr(a):
        return S.trace(a)

    rng = Random(408)
    # Exact positive transfer in configuration coordinates.  The constant
    # Perron vector is fixed; the other columns are orthogonal Walsh signs.
    Q = S.Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])/2
    for k in range(24):
        lam = [S.Integer(1), S.Rational(7,8), S.Rational(4,5), S.Rational(3,4)]
        if k % 2:
            lam[1] = S.Rational(999,1000)
        lam[3] = lam[1]*lam[2]
        K = Q*S.diag(*lam)*Q.T
        ck(all(z>0 for z in K))
        H = S.diag(*[rng.randrange(-3,4) for _ in range(4)])
        A = S.diag(*[rng.randrange(-2,3) for _ in range(4)])
        b = 2*(1+k%3)
        u,v = 1+k%2, 1+(k//2)%3
        L = u+2*b+v
        N = 2*L
        pw = [S.eye(4)]
        for i in range(N):
            pw.append(pw[-1]*K)
        Z=tr(pw[N]); p=u+b//2
        def I(t): return pw[t]*H*pw[L-t]
        def X(l): return I(p+l)-I(p+b+l)
        Y = I(u)-2*I(u+b)+I(u+2*b)
        D=tr(X(0).T*X(0)); E=tr(Y.T*Y)
        if not D: continue
        ck(X(-b//2)-X(b//2)==Y)
        ck(tr(X(-b//2).T*X(b//2))==D)
        Abar=tr(A*pw[N])/Z
        B=A-Abar*S.eye(4)
        central=tr(X(0).T*B*X(0))
        # Compute direct one-slice raw insertion at shifted cut, independently
        # of the paired HS representation, using literal four placement terms.
        for l in range(-b//2,b//2+1):
            xm,xp=X(-l),X(l)
            ck(tr(xp.T*xm)==D)
            a=S.Rational(2*abs(l),b)
            for q in (xm,xp):
                diff=q-X(0)
                ck(tr(diff.T*diff)<=a*a*E)
            raw=0
            for i,j in product(range(2), repeat=2):
                pi,pj=p+i*b,p+j*b
                raw+=(-1)**(i+j)*tr(B*pw[pi-l]*H*pw[N-pi-pj]*H*pw[pj+l])
            pair=tr(xp.T*B*xm)
            ck(raw==pair)
            # Cauchy bound in actual marked score norm, without mark sup cap.
            # |pair-central| <= a sqrt(E)(||B*xm||+||B*X||), squared
            # and weakened by (r+s)^2 <= 2(r^2+s^2) for exact rationals.
            ck((pair-central)**2<=2*a*a*E*(tr((B*xm).T*(B*xm))+tr((B*X(0)).T*(B*X(0)))))
            # Actual finite-period pressure compression: e^(hA) with h=log 2.
            # Remove a half left pad by the exact quadratic form, not a numeric inverse power.
            for sign in (-1,1):
                M=S.diag(*[S.Integer(2)**(sign*A[i,i]) for i in range(4)])
                shifted_trace=tr((K*M)**N)
                inv=tr(xm.T*K.inv()*xm)
                lhs=tr(xm.T*M*xm)
                ck(lhs**N<=shifted_trace*inv**N)
                # The right-end score is included independently.
                invr=tr(xm*K.inv()*xm.T)
                lhsr=tr(xm*M*xm.T)
                ck(lhsr**N<=shifted_trace*invr**N)
        # Pressure tests on the acceleration vector normalized by D,
        # not by its possibly vanishing norm E.
        for sign in (-1,1):
            M=S.diag(*[S.Integer(2)**(sign*A[i,i]) for i in range(4)])
            ck(tr(Y.T*M*Y)**N<=tr((K*M)**N)*tr(Y.T*K.inv()*Y)**N)

    # Exact scalar gapless control of physical-cell shift estimates.
    for n in range(2,65):
        z=F(n*n-1,n*n)
        b=2*n
        # half-cell ratio; E/D=(z^(b/2)-z^(-b/2))^2 ->0.
        y=z**n
        ratio=(y-1/y)**2
        for l in (-n,-1,0,1,n):
            a=F(abs(l),n)
            ck((z**l-1)**2<=a*a*ratio)
    print(f'PASS: {count} exact rational assertions')

if __name__=='__main__':
    run()
