"""Exact controls for the original PM signed pair and a two-state restoration.
Not a Wilson mass-gap proof or counterexample.
"""
from fractions import Fraction as F
from random import Random
import sympy as S


def run():
    checks = 0
    def ck(ok):
        nonlocal checks
        assert bool(ok), checks
        checks += 1
    def norm2(x):
        return S.trace(x.T*x)
    H = S.diag(1,-1)
    # Rational points of the positive transfer path K(t)=[t,e;e,1/t].
    # Its determinant is fixed and its trace decreases as t increases to 1.
    for n in range(2, 10):
        a = S.Rational(1,n)
        b = 2*n
        for delta in map(S.Rational, ['1/16','1/4','1']):
            e = a*delta/2
            last = None
            for k in range(5):
                t = 1-a/(1+a)*(4-k)/4
                K = S.Matrix([[t,e],[e,1/t]])
                ck(K.det()==1-e**2)
                ck(K[0,0]>0 and K.det()>0 and all(v>0 for v in K))
                A = a*H
                u,v = n+1,n+2
                L = u+v+2*b
                p = u+b//2
                pw=[S.eye(2)]
                for _ in range(2*L): pw.append(pw[-1]*K)
                def I(t): return pw[t]*H*pw[L-t]
                def X(l): return I(p+l)-I(p+b+l)
                x = X(0)
                y = X(-b//2)-X(b//2)
                D,E = norm2(x),norm2(y)
                ck(D>0)
                R = (S.trace(pw[b])**2/K.det()**b)-4
                ck(E==R*D)
                if last is not None: ck(R<last)
                last=R
                if k==4:
                    r=(1-e)/(1+e)
                    ck(R==(1-r**b)**2/r**b)
                # Same full-period centering and fixed original mark.
                B=A-S.trace(A*pw[2*L])/S.trace(pw[2*L])*S.eye(2)
                ck(all(abs(B[i,i])<=2*a for i in range(2)))
                for l in (1,b//2):
                    xp,xm=X(l),X(-l)
                    U=(xp+xm)/2-x
                    V=(xp-xm)/2
                    q=lambda z,w:S.trace(z.T*B*w)
                    ck(q(xp,xm)==q(xm,xp))
                    ck(q(xp,xm)-q(x,x)==2*q(U,x)+q(U,U)-q(V,V))
                    ck(norm2(V)<=S.Rational(l,b)**2*E)
                    if l==b//2: ck(4*q(V,V)==q(y,y))
    # Full folded second moment bound and even remainder on rational spectra.
    rng=Random(408)
    for _ in range(160):
        b=2*rng.randint(1,6)
        l=rng.randint(0,b//2)
        alpha=F(2*l,b)
        j=rng.randint(2,10); J=rng.randint(0,6)
        v=F(rng.randint(1,9),10)
        zs=[F(rng.randint(1,19),20) for _ in range(5)]
        weights=[F(rng.randint(1,8),9) for _ in zs]
        Fstar=sum(weights)
        ys=[z**b for z in zs]
        W=[(1+y**J)*y**j*w for y,w in zip(ys,weights)]
        D=sum(W)
        fs=[(1-y)**2/y for y in ys]
        m2=sum(w*f*f for w,f in zip(W,fs))/D
        fv=(1-v)**2/v
        ck(m2<=fv**2+2*v**(j-2)*Fstar/D)
        U=[(z**l+z**(-l))/2-1 for z in zs]
        V=[(z**l-z**(-l))/2 for z in zs]
        ck(sum(w*u*u for w,u in zip(W,U))/D<=alpha**4*m2/64)
        ck(sum(w*t*t for w,t in zip(W,V))<=F(l,b)**2*sum(w*f for w,f in zip(W,fs)))
    print(f'PASS: {checks} exact assertions')

if __name__=='__main__': run()
