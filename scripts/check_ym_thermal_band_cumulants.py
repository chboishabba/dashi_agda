"""TG79: actual anchor plaquette adjacency moments and thermal jet algebra.
No continuous Wilson integration or kernel acceptance is claimed.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial
import sympy as S

checks = 0

def check(v):
    global checks
    assert v
    checks += 1

planes = tuple(combinations(range(3), 2))
zero = (0, 0, 0)


def shift(x, i, d=1, N=None):
    y = tuple(a + d * (j == i) for j, a in enumerate(x))
    return tuple(a % N for a in y) if N else y


def edges(p, N=None):
    x, (i, j) = p
    return ((x, i), (shift(x, j, N=N), i), (x, j),
            (shift(x, i, N=N), j))


def incident(e, N=None):
    x, i = e
    for j in range(3):
        if i != j:
            ij = tuple(sorted((i, j)))
            yield x, ij
            yield shift(x, j, -1, N), ij


def neighbours(p, N=None):
    return tuple(sorted({q for e in edges(p, N) for q in incident(e, N)} - {p}))


def walk_moments(kmax, N=None):
    origin = (zero, planes[0])
    dist = {origin: 1}
    out = [1]
    for _ in range(kmax):
        nxt = defaultdict(int)
        for p, n in dist.items():
            ns = neighbours(p, N)
            check(len(ns) == 12)
            for q in ns:
                nxt[q] += n
        dist = nxt
        out.append(dist.get(origin, 0))
    return out

# Literal center flip on all spatial plaquettes of an even torus.
for N in (4, 6, 8, 10):
    for x in product(range(N), repeat=3):
        def z(e):
            y, i = e
            return (-1)**sum(y[:i])
        for ij in planes:
            p = x, ij
            a = edges(p, N)
            check(z(a[0])*z(a[1])*z(a[2])*z(a[3]) == -1)
            ns = neighbours(p, N)
            check(len(ns) == 12)
            check(all(len(set(a) & set(edges(q, N))) == 1 for q in ns))

# Independent exact Laurent-polynomial construction of H(k)^*H(k)-4I.
# Dictionary exponent -> integer; zero exponents implement the torus average
# for fixed order once the side is larger than the exponent range.
def add(a, b):
    c = defaultdict(int, a)
    for e, v in b.items():
        c[e] += v
    return {e: v for e, v in c.items() if v}


def mul(a, b):
    c = defaultdict(int)
    for e, v in a.items():
        for f, w in b.items():
            c[tuple(x+y for x,y in zip(e,f))] += v*w
    return {e: v for e, v in c.items() if v}


def adj(a):
    return {tuple(-x for x in e):v for e,v in a.items()}


def mm(A, B):
    out = [[{} for _ in range(3)] for _ in range(3)]
    for i,j,k in product(range(3), repeat=3):
        out[i][j] = add(out[i][j], mul(A[i][k], B[k][j]))
    return out

H = [[{} for _ in range(3)] for _ in range(3)]
for j, (i, k) in enumerate(planes):
    H[i][j] = {zero:1, shift(zero,k,-1):1}
    H[k][j] = {zero:1, shift(zero,i,-1):1}
A = mm([[adj(H[j][i]) for j in range(3)] for i in range(3)], H)
for i in range(3):
    A[i][i] = add(A[i][i], {zero:-4})
for i,j in product(range(3), repeat=2):
    check(A[i][j] == adj(A[j][i]))

K = 8
M = [[{zero:1} if i==j else {} for j in range(3)] for i in range(3)]
mom = []
for k in range(K+1):
    mom.append(Q(sum(M[i][i].get(zero,0) for i in range(3)),3))
    for i in range(3):
        check(M[i][i].get(zero,0) == mom[-1])
    if k < K:
        M = mm(M, A)
check(mom == walk_moments(K))
# Finite periodic walk counts have no wrapping when k<N.
check(mom == walk_moments(K, 10))
check(mom[:3] == [1,0,12])


def cumulants(m):
    c = [Q(0)]
    for k in range(1,len(m)):
        c.append(m[k]-sum(comb(k-1,j-1)*c[j]*m[k-j] for j in range(1,k)))
    return c

cum = cumulants(mom)
check(cum[2] == 12)
check(cum[4] == mom[4]-3*mom[2]**2)

# Weak-temporal physical normalized curvature g=(11+5A)/420.
gmom = [sum(Q(comb(k,j)*11**(k-j)*5**j,420**k)*mom[j]
            for j in range(k+1)) for k in range(K+1)]
gcum = cumulants(gmom)
check(gcum[1] == Q(11,420))
check(gcum[2] == Q(1,588))
for k in range(2,K+1):
    check(gcum[k] == cum[k]/84**k)
check(Q(3)*gcum[2] == Q(1,196))

# Formal trace-exponential/log coefficients, with exact matrix moments for
# noncommuting higher-order terms. The highest power in the thermal period
# at order s^(2k) must come solely from the second-order block.
# This finite comparator does not assert a uniform Taylor radius.
T = S.symbols('T')
I = S.eye(3)
for seed in range(1,9):
    G = S.Matrix([[seed,2,-1],[2,0,seed%3],[-1,seed%3,-seed]])
    H4 = S.Matrix([[0,1,2],[1,seed,0],[2,0,-1]])
    H6 = S.Matrix([[1,0,1],[0,0,2],[1,2,seed]])
    # variable y=s^2, exponent T*(G*y/2+H4*y^2/24+H6*y^3/720)
    pol = [S.zeros(3),G/2,H4/24,H6/720]
    def pmul(a,b):
        c=[S.zeros(3) for _ in range(4)]
        for i in range(4):
            for j in range(4-i): c[i+j] += a[i]*b[j]
        return c
    power=[I,S.zeros(3),S.zeros(3),S.zeros(3)]
    E=[I,S.zeros(3),S.zeros(3),S.zeros(3)]
    for l in range(1,4):
        power=pmul(power,pol)
        for k in range(1,4): E[k]+=T**l*power[k]/factorial(l)
    e=[S.expand(S.trace(x)/3) for x in E]
    log=[0,e[1],S.expand(e[2]-e[1]**2/2),
         S.expand(e[3]-e[1]*e[2]+e[1]**3/3)]
    m=[Q(1)]+[Q(S.trace(G**k)/3) for k in range(1,4)]
    c=cumulants(m)
    for k in range(1,4):
        p=S.Poly(log[k],T)
        check(p.degree()<=k)
        check(p.nth(k)==S.Rational(c[k].numerator,c[k].denominator)/ (2**k*factorial(k)))
    check(S.expand(24*log[2]-T*S.trace(H4)/3-3*T*T*(S.trace(G*G)/3-(S.trace(G)/3)**2))==0)

# Scalar log-series cumulant identity through all tested orders.
for vals in product(range(-2,3),repeat=3):
    m=[sum(Q(v)**k for v in vals)/3 for k in range(K+1)]
    c=cumulants(m)
    e=[m[k]/(2**k*factorial(k)) for k in range(K+1)]
    l=[Q(0)]
    for k in range(1,K+1):
        l.append(e[k]-sum((j*l[j]*e[k-j] for j in range(1,k)), Q(0))/k)
        check(l[k]==c[k]/(2**k*factorial(k)))

# Actual CE2 fast relative-energy pair decomposition: exact rational
# geometric remainder bounds, retaining the full excited weights (no D loss).
# Ratios at most alpha are fast; a finite geometric truncation is used on
# precisely those pairs, not on the soft or repeated-energy sector.
for a,b,c in product(range(1,10), repeat=3):
    r=[Q(1),Q(a,10),Q(b,10),Q(c,10)]
    r[1:]=sorted(r[1:], reverse=True)
    for period in (2,4,8):
        D=sum(x**period for x in r[1:])
        w=[Q(0)]+[x**period/D for x in r[1:]]
        for m in (0,2,5):
            alpha=Q(3,4)
            eta=alpha**(m+1)/(1-alpha)
            for i,j in combinations(range(1,4),2):
                q=r[j]/r[i]
                if q>alpha: continue
                k=(r[i]+r[j])*sum(r[i]**(period-1-n)*r[j]**n for n in range(period))/D
                k0=(w[i]-w[j])*(1+2*sum(q**n for n in range(1,m+1)))
                check(k==(w[i]-w[j])*(1+q)/(1-q))
                check(0<=k-k0<=2*w[i]*eta)
            for j in range(1,4):
                q=r[j]
                if q>alpha: continue
                v=(1+w[j])*(1+q)/(1-q)
                v0=(1+w[j])*(1+2*sum(q**n for n in range(1,m+1)))
                check(0<=v-v0<=4*eta)

# Augmented original temporal row: normalized first and distinct-link
# second density derivatives. The exact controls use arbitrary finite rows;
# the analytic derivation identifies the bounded SU(2) raw link scores.
for z in product(range(1,4), repeat=3):
    p=[Q(v,sum(z)) for v in z]
    def mean(x): return sum(a*b for a,b in zip(p,x))
    for u,v in product(product(range(-1,2), repeat=3), repeat=2):
        m=mean(u); n=mean(v)
        a=[x-m for x in u]; b=[x-n for x in v]
        cv=mean([x*y for x,y in zip(a,b)])
        h=[x*y-cv for x,y in zip(a,b)]
        check(mean(a)==0 and mean(h)==0)
        check(max(map(abs,a))<=2 and max(map(abs,h))<=5)
        f=[Q(3),Q(-2),Q(1)]; f=[x-mean(f) for x in f]
        var=mean([x*x for x in f])
        check(mean([x*y for x,y in zip(a,f)])**2<=4*var)
        check(mean([x*y for x,y in zip(h,f)])**2<=25*var)
# Adjacent-period exact occupation and the soft-band upper.
for a,b,c in product(range(1,10), repeat=3):
    r=[Q(a,10),Q(b,10),Q(c,10)]
    for period in (4,6,8):
        D=sum(x**period for x in r)
        w=[x**period/D for x in r]
        A=sum(t*(1/(x*x)-1) for t,x in zip(w,r))
        check(A==sum(x**(period-2) for x in r)/D-1)
        check(0<=A<=1/min(r)**2-1)

print('adjacency moments:', [str(v) for v in mom])
print('adjacency cumulants:', [str(v) for v in cum])
print('normalized curvature cumulants:', [str(v) for v in gcum])
print('leading even log-thermal derivatives:', [str(gcum[k]*Q(factorial(2*k),2**k*factorial(k))) for k in range(1,K+1)])
print(checks,'exact checks PASS')
