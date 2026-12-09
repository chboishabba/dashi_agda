"""Exact finite controls: normalized conductor budgets and rational bubble jets."""
from fractions import Fraction as F
from random import Random
from itertools import product
import json


def conductor():
    rng = Random(369)
    checks = 0
    for _ in range(8):
        def thread():
            levels = [[F(rng.randrange(-3, 4))]]
            for d in range(2):
                nxt = []
                for a in levels[-1]:
                    r = [F(rng.randrange(-4, 5), 4) for _ in range(3)] * 27
                    m = sum(r) / 81
                    nxt.extend(a + (v-m)/81**d for v in r)
                levels.append(nxt)
            return levels
        x, y = thread(), thread()
        def energies(z):
            return [sum(v*v for v in a)/len(a) for a in z]
        ex, ey = energies(x), energies(y)
        es = energies([[a+b for a,b in zip(u,v)] for u,v in zip(x,y)])
        ed = energies([[a-b for a,b in zip(u,v)] for u,v in zip(x,y)])
        for z in (x,y):
            for d in (0,1):
                assert all(sum(z[d+1][81*i:81*(i+1)])/81 == a for i,a in enumerate(z[d]))
                checks += len(z[d])
        for n in range(3):
            for m in range(n,3):
                assert es[m]-es[n]+ed[m]-ed[n] == 2*(ex[m]-ex[n]+ey[m]-ey[n])
                checks += 1
        for p in range(32):
            q = 4*p+3
            assert 4*F(1,q+1) == F(1,p+1)
            def cut(e):
                return next(n for n in range(3) if e[-1]-e[n] <= F(1,q+1))
            n = max(cut(ex),cut(ey))
            for m in range(n,3):
                assert es[m]-es[n]+ed[m]-ed[n] <= F(1,p+1)
                assert 0 <= es[m]-es[n] <= F(1,p+1)
                assert 0 <= ed[m]-ed[n] <= F(1,p+1)
                checks += 3
    return checks


# Rectangular real rational Hilbert-Schmidt bubble, coefficients p^i l^j.
I = tuple(sorted(product(range(3),range(2)), key=lambda a:(sum(a),a)))
Z = (0,0)
def add(a,b): return tuple(tuple(x+y for x,y in zip(u,v)) for u,v in zip(a,b))
def scale(a,s): return tuple(tuple(s*x for x in u) for u in a)
def mul(a,b): return tuple(tuple(sum(x*y for x,y in zip(u,v)) for v in zip(*b)) for u in a)
def dot(a,b): return sum(x*y for u,v in zip(a,b) for x,y in zip(u,v))
def norm(a): return sum(abs(x) for u in a for x in u)
def mat(r,c,f): return tuple(tuple(F(f(i,j)) for j in range(c)) for i in range(r))
def inv2(a):
    d=a[0][0]*a[1][1]-a[0][1]*a[1][0]
    return ((a[1][1]/d,-a[0][1]/d),(-a[1][0]/d,a[0][0]/d))
def ix(a,b): return a[0]-b[0],a[1]-b[1]
def pairs(a): return [(b,ix(a,b)) for b in I if ix(a,b) in I]
def triples(a): return [(b,c,d) for b,e in pairs(a) for c,d in pairs(e)]
def op(L,R,a,x): return sum_m((mul(mul(L[b],x),R[c]) for b,c in pairs(a)))
def sum_m(xs):
    r=mat(2,2,lambda i,j:0)
    for x in xs: r=add(r,x)
    return r


def bubbles():
    rng=Random(729); checks=0; nonzero=0; first_order=0
    for _ in range(32):
        def stiffness():
            x=F(rng.randrange(-2,3),8)
            return {a:(((F(2),x),(x,F(3))) if a==Z else mat(2,2,lambda i,j:F((i+j+1)*rng.randrange(-1,2),16))) for a in I}
        L,R=stiffness(),stiffness()
        # Symmetrize coefficient matrices, not merely the constant block.
        for H in (L,R):
            for a in I: H[a]=scale(add(H[a],tuple(zip(*H[a]))),F(1,2))
        B={a:mat(2,2,lambda i,j:F(rng.randrange(-3,4),4)) for a in I}
        il,ir=inv2(L[Z]),inv2(R[Z]); X={}
        for a in I:
            rhs=add(B[a],scale(sum_m(op(L,R,b,X[c]) for b,c in pairs(a) if b!=Z),-1))
            X[a]=mul(mul(il,rhs),ir)
        zero=mat(2,2,lambda i,j:0)
        for exact_first in (False,True):
            T={a:(X[a] if sum(a)<=1 else zero) for a in I}
            if not exact_first: T[(1,0)]=add(T[(1,0)],mat(2,2,lambda i,j:F(1,32) if i==j else 0))
            AT={a:sum_m(op(L,R,b,T[c]) for b,c in pairs(a)) for a in I}
            res={a:add(B[a],scale(AT[a],-1)) for a in I}
            # Exact inverse coefficient majorant: use 1/(mL*mR) from Gershgorin.
            def floor(H): return min(H[Z][i][i]-sum(abs(H[Z][i][j]) for j in range(2) if i!=j) for i in range(2))
            C={Z:1/(floor(L)*floor(R))}
            for a in I[1:]: C[a]=C[Z]*sum(sum(norm(L[u])*norm(R[v]) for u,v in pairs(b))*C[c] for b,c in pairs(a) if b!=Z)
            E={a:add(X[a],scale(T[a],-1)) for a in I}
            for a in I:
                q=sum(dot(B[b],X[c]) for b,c in pairs(a))
                v=2*sum(dot(B[b],T[c]) for b,c in pairs(a))-sum(dot(T[b],AT[c]) for b,c in pairs(a))
                err=sum(dot(res[b],E[c]) for b,c in pairs(a))
                bound=sum(norm(res[b])*C[c]*norm(res[d]) for b,c,d in triples(a))
                assert q-v==err and abs(err)<=bound
                if exact_first and sum(a)<=3: assert err==0 and bound==0
                checks+=2; first_order+=int(exact_first and sum(a)<=3); nonzero+=int(err!=0)
    return dict(jet_assertions=checks,first_order_zero=first_order,nonzero_errors=nonzero)


if __name__=='__main__': print(json.dumps(dict(conductor=conductor(),**bubbles()),sort_keys=True))
