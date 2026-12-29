"""Exact finite P.97 conditional reference tilt controls, not Wilson integration."""
from fractions import Fraction as Q
from itertools import product, combinations
from random import Random

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1


def normalize(d):
    z = sum(d.values())
    assert z > 0
    return {k: v/z for k, v in d.items()}


def marginal(d, key):
    out = {}
    for x, v in d.items():
        y = key(x)
        out[y] = out.get(y, Q(0)) + v
    return out


def expect(d, f):
    return sum(v*f(x) for x, v in d.items())


def cov(d, f, g):
    return expect(d, lambda x: f(x)*g(x))-expect(d, f)*expect(d, g)


def tv(a, b):
    return sum(abs(a.get(k, 0)-b.get(k, 0)) for k in a.keys() | b.keys())/2


def sharp_bound(d, v):
    # v <= d/(1+sqrt(1-d^2)), tested without floating arithmetic.
    return 0 <= v <= d and d*v*v-2*v+d >= 0

rng = Random(369408)
for delta in (Q(1, 2), Q(1, 10), Q(1, 1000), Q(1, 10**12)):
    for trial in range(24):
        tb = normalize({(t,b):Q(rng.randrange(1,20)) for t,b in product(range(2),range(3))})
        # Each H row has density in [1-delta,1+delta] against uniform Haar.
        mu = {}
        for (t,b), p in tb.items():
            e = delta*Q(rng.randrange(-10,11),10)
            row = [1+e, 1-e, Q(1)]
            rng.shuffle(row)
            check(sum(row)==3)
            for h,r in enumerate(row):
                check(1-delta <= r <= 1+delta)
                mu[t,b,h]=p*r/3
        mt = marginal(mu,lambda x:x[0])
        for amp in (1,10**3,10**12,10**60):
            # S-adaptive reference weights, including zero likelihood on some H.
            W={(t,h):Q(rng.randrange(0,5))*amp**((t+h)%3) for t,h in product(range(2),range(3))}
            for t in range(2):
                W[t,t]=max(1,W[t,t])
            Z={t:sum(p*W[t,h] for (tt,b,h),p in mu.items() if tt==t)/mt[t] for t in range(2)}
            nu=normalize({x:p*W[x[0],x[2]] for x,p in mu.items()})
            J={t:sum(W[t,h] for h in range(3))/3 for t in range(2)}
            haar=normalize({x:p*J[x[0]] for x,p in mu.items()})
            for t in range(2):
                check((1-delta)*J[t]<=Z[t]<=(1+delta)*J[t])
            # Direct comparison on the joint marked and untouched marginal.
            check(sharp_bound(delta,tv(marginal(nu,lambda x:x[:2]),marginal(haar,lambda x:x[:2]))))
            bar=normalize({x:p*Z[x[0]] for x,p in mu.items()})
            check(marginal(nu,lambda x:x[0])==marginal(bar,lambda x:x[0]))
            for t in range(2):
                aa=normalize({b:p for (tt,b),p in marginal(nu,lambda x:(x[0],x[1])).items() if tt==t})
                bb=normalize({b:p for (tt,b),p in tb.items() if tt==t})
                v=tv(aa,bb)
                check(sharp_bound(delta,v))
                for b in bb:
                    ratio=aa[b]/bb[b]
                    check((1-delta)/(1+delta)<=ratio<=(1+delta)/(1-delta))
            # The conditional normalizer can change the T law, and only that
            # part of the perturbation is not controlled by the near-Haar cap.
            wf=normalize({x:p*W[x[0],x[2]]/Z[x[0]] for x,p in mu.items()})
            check(marginal(wf,lambda x:x[0])==mt)
            for a,b in ((1,1),(10**6,10**12)):
                f=lambda x:a*(x[1]-1)
                g=lambda x:b*(2*x[0]-1)*(x[1]-1)
                for u,v in ((nu,bar),(nu,haar),(wf,mu)):
                    check(abs(expect(u,f)-expect(v,f))<=2*delta*a)
                    check(abs(expect(u,g)-expect(v,g))<=2*delta*b)
                    check(abs(expect(u,lambda x:f(x)*g(x))-expect(v,lambda x:f(x)*g(x)))<=2*delta*a*b)
                    check(abs(cov(u,f,g)-cov(v,f,g))<=6*delta*a*b)
                    g1=lambda x:b*(1-x[1])
                    diff=lambda d:cov(d,f,g)-cov(d,f,g1)
                    check(abs(diff(u)-diff(v))<=12*delta*a*b)

# Sharp two-point example: arbitrary l,u and a two-point base law with mean sqrt(lu).
for k in (2,3,4,8,16,32):
    l,u=Q(1),Q(k*k)
    p=Q(1,k+1)
    q=u*p/(u*p+l*(1-p))
    check(q-p==Q(k-1,k+1))
    check(p*u+(1-p)*l==k)

# No control of an altered untouched marginal: exact Haar and an arbitrary T-only tilt.
mu={(t,b,h):Q(1,4) for t,h in product(range(2),range(2)) for b in (t,)}
nu=normalize({x:p*(1 if x[0]==0 else 10**12) for x,p in mu.items()})
check(expect(mu,lambda x:x[1])==Q(1,2))
check(expect(nu,lambda x:x[1])>Q(99,100))
# Signed likelihoods lack the positive mixture argument (conditional normalization near zero).
# H uniform conditional B, perturbed by +/- eps. W(0)=1,W(1)=-1+eps^2.
eps=Q(1,1000)
mu={(b,h):Q(1,4)*(1+eps*(1 if b==h else -1)) for b,h in product(range(2),repeat=2)}
w={0:Q(1),1:-1+eps*eps}
z=sum(p*w[h] for (b,h),p in mu.items())
check(z==eps*eps/2)
check(abs(sum(p*w[h]*b for (b,h),p in mu.items())/z-Q(1,2))>100)
print(f'{checks} exact assertions PASS')
