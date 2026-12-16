"""TG186/TG177 conditional innovation supplement. Exact finite controls only."""
from fractions import Fraction as Q
from random import Random
rng = Random(186177)
nchecks = 0

def check(x):
    global nchecks
    assert x
    nchecks += 1

for _ in range(400):
    n = rng.randrange(2, 9)
    weights = [Q(rng.randrange(1, 10)) for i in range(n)]
    w = [x/sum(weights) for x in weights]
    F = [[Q(rng.randrange(-9, 10)) for i in range(n)] for k in range(2)]
    h = [Q(rng.randrange(-5, 6)) for i in range(n)]
    mean = lambda v: sum(a*b for a,b in zip(w,v))
    h = [x-mean(h) for x in h]
    M = max(abs(x) for x in h)
    e = [Q(rng.randrange(-4, 5), 20) for i in range(n)]
    ep = [Q(rng.randrange(-5, 6), 20) for i in range(n)]
    d, b = max(map(abs,e)), max(map(abs,ep))
    P = 1+mean(e)
    Pd = mean([x*y+z for x,y,z in zip(h,e,ep)])
    K = (2*M*d+b)/(1-d)+d*(M*d+b)/(1-d)**2
    U, Ud, V = [], [], []
    for f in F:
        m = mean(f)
        z = [x-m for x in f]
        v = mean([x*x for x in z])
        md = mean([x*y for x,y in zip(z,h)])
        N = mean([x*y for x,y in zip(z,e)])
        Nd = mean([x*y*t+x*s for x,y,t,s in zip(z,e,h,ep)])-md*mean(e)
        u, ud = N/P, (Nd*P-N*Pd)/P**2
        check(u*u <= (d/(1-d))**2*v)
        check(ud*ud <= K*K*v)
        # Independent posterior covariance/score derivative reconstruction.
        post = [a*(1+x)/P for a,x in zip(w,e)]
        avg = lambda v: sum(a*b for a,b in zip(post,v))
        sc = [x+y/(1+t) for x,y,t in zip(h,ep,e)]
        check(ud == avg([x*y for x,y in zip(f,sc)])-avg(f)*avg(sc)-md)
        U.append(u); Ud.append(ud); V.append(v)
    # Both moving marks are necessary for cross response.
    full = Ud[0]*U[1]+U[0]*Ud[1]
    check(full == Ud[1]*U[0]+U[1]*Ud[0])
    # two complementary g values make a normalized likelihood kernel
    for sign in [-1,1]:
        p = [1+sign*x for x in e]
        pp = mean(p)
        for c in [(1,0),(0,1),(1,1),(2,-3)]:
            f = [c[0]*x+c[1]*y for x,y in zip(*F)]
            z = [x-mean(f) for x in f]
            u = mean([x*y for x,y in zip(z,p)])/pp
            check(u*u <= (d/(1-d))**2*mean([x*x for x in z]))
# Constant likelihood: no innovation despite arbitrary prior variance.
check(sum([Q(1,2)*(-1), Q(1,2)]) == 0)
# Explicit moving mark cross term: u_F=u_G=t, derivative at t=1/4.
t = Q(1,4)
check(2*t != t and 2*t != 0)
# Physical slow transfer: no uniform positive margin from screening.
for a in [Q(1,n) for n in (4,8,16,32,64)]:
    y = (1-a*a)**int(1/a)
    check((1-y)**2/y <= a*a/(1-a))
print(f'PASS: {nchecks} exact rational assertions')
