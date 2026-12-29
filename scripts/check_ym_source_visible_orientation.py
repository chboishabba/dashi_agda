"""P.61: exact stencil and source-compression controls, local SU2 probes.
No full Wilson integration, spectral gap, or uniform analytic validation.
"""
from fractions import Fraction as F
from itertools import product, combinations
import random
import numpy as np
from scipy.special import ive


def shift(x, j, s):
    y = list(x); y[j] += s
    return tuple(y)


def arms(e):
    x, i = e
    for j in range(len(x)):
        if j != i:
            for s in (-1, 1):
                y = shift(x, j, s)
                t = x if s == 1 else y
                yield ((t, j), s), ((y, i), 1), ((shift(t, i, 1), j), -s)


def phi(e, arm, get):
    return sum(s * get(l) for l, s in arm) - get(e)


def qmul(a, b):
    return np.r_[a[0]*b[0]-np.dot(a[1:],b[1:]),
                 a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]


def qexp(v):
    t = np.linalg.norm(v)
    return np.r_[np.cos(t), np.sinc(t/np.pi)*v]


def qword(arm, get):
    a = np.array([1.,0.,0.,0.])
    for l,s in arm:
        b = get(l).copy(); b[1:] *= s
        a = qmul(a,b)
    return a


def run():
    count = 0
    def check(ok):
        nonlocal count
        assert ok
        count += 1
    rng = random.Random(61)
    # Actual original arm incidence: signed plaquette + probe correction.
    for d in (3,4):
        for i in range(d):
            for rep in range(12):
                e = ((0,)*d,i)
                table = {}; potentials = {}
                def a(l):
                    if l not in table: table[l]=F(rng.randint(-9,9),7)
                    return table[l]
                def p(x):
                    if x not in potentials: potentials[x]=F(rng.randint(-9,9),11)
                    return potentials[x]
                def gauge(l):
                    x,j=l
                    return a(l)+p(shift(x,j,1))-p(x)
                def corrected(arm, get):
                    l=arm[1][0]
                    return phi(e,arm,get)+sum(phi(l,b,get) for b in arms(l))/(2*(d-1))
                def reopened(arm):
                    l=arm[1][0]
                    return sum(s*a(k) for k,s in arm if k!=l)+sum(sum(s*a(k) for k,s in b) for b in arms(l))/(2*(d-1))
                for b,c in combinations(list(arms(e)),2):
                    v=corrected(b,a)-corrected(c,a)
                    check(v==reopened(b)-reopened(c))
                    check(v==corrected(b,gauge)-corrected(c,gauge))
    # Exact block Gaussian Wick row bound: K=T P T^t, P orthoprojector.
    # Synthetic rational matrices; tests the algebra, not Wilson spectra.
    for rep in range(48):
        n, blocks, r = 5,4,3
        v=[F(rng.randint(1,5)) for _ in range(n)]; vv=sum(x*x for x in v)
        P=[[F(i==j)-v[i]*v[j]/vv for j in range(n)] for i in range(n)]
        T=[[F(rng.randint(-3,3),3) for _ in range(n)] for _ in range(blocks*r)]
        cap=max(sum(map(abs,row)) for row in T)*max(sum(abs(row[j]) for row in T) for j in range(n))
        K=[[sum(T[i][a]*P[a][b]*T[j][b] for a in range(n) for b in range(n)) for j in range(blocks*r)] for i in range(blocks*r)]
        C=[[2*sum(K[i][j]**2 for i in range(e*r,(e+1)*r) for j in range(f*r,(f+1)*r)) for f in range(blocks)] for e in range(blocks)]
        for e in range(blocks):
            check(sum(C[e])<=2*cap*sum(K[i][i] for i in range(e*r,(e+1)*r)))
            check(sum(C[e])<=2*r*cap**2)
        alpha=[F(rng.randint(-5,5),7) for _ in range(blocks)]
        check(sum(alpha[i]*C[i][j]*alpha[j] for i in range(blocks) for j in range(blocks))<=2*r*cap**2*sum(x*x for x in alpha))
    # Exact source band inequality with diagonal D (positive eigenvalues squares).
    for rep in range(80):
        d=[F(1,2**k) for k in range(1,9)]
        v=[F(rng.randint(-8,8),5) for _ in d]
        z=[F(rng.randint(-8,8),11) for _ in d]
        for t in [F(1,2**j) for j in range(1,17)]:
            band=[i for i,x in enumerate(d) if x*x<=t]
            cost=sum((d[i]*(d[i]*v[i]+z[i]))**2 for i in band)
            check(cost<=2*t*t*sum(x*x for x in v)+2*t*sum(x*x for x in z))
            check(sum((d[i]*d[i]*v[i])**2 for i in band)<=t*t*sum(x*x for x in v))
    exact=count
    # Literal SU2 conditional means for local deterministic exterior fixtures.
    # All six 4D staples used at every integrated parallel probe.
    nrng=np.random.default_rng(61)
    for i in range(4):
        e=((0,)*4,i); table={}
        def a(l):
            if l not in table: table[l]=nrng.normal(size=3)*0.25
            return table[l]
        aa=list(arms(e)); bs=[]
        for b in aa:
            l=b[1][0]
            bs.append(phi(e,b,a)+sum(phi(l,c,a) for c in arms(l))/6)
        q=sum(np.dot(bs[j]-bs[k],bs[j]-bs[k]) for j,k in combinations(range(6),2))/12
        for g in (1/8,1/16,1/32,1/64,1/128,1/256):
            def link(l): return qexp(g*a(l))
            means=[]
            for b in aa:
                l=b[1][0]
                S=sum((qword(c,link) for c in arms(l)),np.zeros(4))
                R=np.linalg.norm(S); n=S/R; kap=R/g**2
                att=ive(2,kap)/ive(1,kap)
                def replaced(k): return n if k==l else link(k)
                means.append((att,qword(b,replaced)))
            O=sum(r*s*(1-np.dot(u,v)) for (r,u),(s,v) in combinations(means,2))/(6*g**2)
            err=abs(O-q)
            check(np.isfinite(O) and O>=-1e-10)
            check(err<=4*g)
            chord=sum(r*s*np.dot(u-v,u-v) for (r,u),(s,v) in combinations(means,2))/(12*g**2)
            check(abs(O-chord)<=1e-9)
    print(f'{exact} exact assertions, {count-exact} numerical probes PASS')


if __name__=='__main__':
    run()
