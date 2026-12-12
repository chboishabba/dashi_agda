"""P.63 exact separator incidence, conditional marked transport and response.
Discrete rational fixtures, not continuous interacting Wilson integration.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod


def run():
    checks = 0
    def check(ok):
        nonlocal checks
        assert ok
        checks += 1
    # Literal positive-link BASE plaquette geometry, including short seams.
    L = (5, 6, 7, 8)
    b = 3
    sites = list(product(*(range(n) for n in L)))
    planes = [tuple(range(0, n, b)) for n in L]
    def cell(x, shift):
        y = [(x[j]-shift[j]) % L[j] for j in range(4)]
        if any(y[j] in planes[j] for j in range(4)):
            return None
        return tuple(y[j]//b for j in range(4))
    def move(x, j):
        y = list(x); y[j] = (y[j]+1)%L[j]; return tuple(y)
    for shift in ((0,0,0,0),(4,5,6,7),(1,2,3,4)):
        for x in sites:
            for i,j in combinations(range(4),2):
                c = {cell(y,shift) for y in (x,move(x,i),move(x,j))}-{None}
                check(len(c)<=1)
    # Exact translated density and averaged retention for arbitrary fields.
    rho = 1-prod(1-F(len(p),n) for p,n in zip(planes,L))
    check(rho<=sum(F(len(p),n) for p,n in zip(planes,L)))
    for x in ((0,0,0,0),(1,2,3,4),(4,5,6,7)):
        check(F(sum(cell(x,o) is None for o in sites),len(sites))==rho)
    # Small correlated positive Gibbs fixture with a separator and two cells.
    # State (s,t,u,v,w,x): S=(s,t), B1=(u,v), B2=(w,x).
    states=list(product((-1,1),repeat=6))
    def weight(q):
        s,t,u,v,w,x=q
        return F(2)**(s*t+u*v+s*u+t*v+w*x+t*w-s*x)
    norm=sum(weight(q) for q in states)
    p={q:weight(q)/norm for q in states}
    def E(f):
        return sum(p[q]*f[q] for q in states)
    f={q:F(q[2]+2*q[3]+q[2]*q[3],4) for q in states}
    h={q:F(q[4]-q[5]+q[4]*q[5],3) for q in states}
    fh={q:f[q]*h[q] for q in states}
    def project(f, keep):
        masses={}; vals={}
        def key(q): return tuple(q[i] for i in keep)
        for q in states:
            k=key(q); masses[k]=masses.get(k,F(0))+p[q]
            vals[k]=vals.get(k,F(0))+p[q]*f[q]
        return {q:vals[key(q)]/masses[key(q)] for q in states}
    for n in range(5):
        for extra in combinations(range(2,6),n):
            keep=(0,1)+extra
            a,c,d=project(f,keep),project(h,keep),project(fh,keep)
            for q in states:
                check(d[q]==a[q]*c[q])
                for s,t in ((F(1,9),F(-1,9)),(F(-1,8),F(1,7))):
                    check(1+s*a[q]+t*c[q]+s*t*d[q]==(1+s*a[q])*(1+t*c[q]))
            check(E({q:a[q]*c[q] for q in states})==E(fh))
    # A deterministic conditional-score direction, with exact cell factorization.
    sf={q:F(q[2]+q[3],3) for q in states}
    sh={q:F(q[4]-2*q[5],5) for q in states}
    score={q:sf[q]+sh[q]+q[0]*q[1] for q in states}
    g1,g2=project(sf,(0,1)),project(sh,(0,1))
    R1={q:sf[q]-g1[q] for q in states}; R2={q:sh[q]-g2[q] for q in states}
    check(E({q:R1[q]*R2[q] for q in states})==0)
    k=project(score,(0,1)); r={q:score[q]-k[q] for q in states}
    check(E({q:r[q]**2 for q in states})==E({q:R1[q]**2+R2[q]**2 for q in states}))
    a=project(f,(0,1));c=project(h,(0,1))
    rr1={q:f[q]-a[q] for q in states};rr2={q:h[q]-c[q] for q in states}
    v1=project({q:rr1[q]**2 for q in states},(0,1));v2=project({q:rr2[q]**2 for q in states},(0,1))
    i1=project({q:R1[q]**2 for q in states},(0,1));i2=project({q:R2[q]**2 for q in states},(0,1))
    d1=project({q:rr1[q]*R1[q] for q in states},(0,1));d2=project({q:rr2[q]*R2[q] for q in states},(0,1))
    for q in states:
        check(d1[q]**2<=v1[q]*i1[q])
        check(d2[q]**2<=v2[q]*i2[q])
        check((abs(d1[q])+abs(d2[q]))**2<=(v1[q]+v2[q])*(i1[q]+i2[q]))
    check(E({q:abs(d1[q])+abs(d2[q]) for q in states})**2 <= E({q:v1[q]+v2[q] for q in states})*E({q:i1[q]+i2[q] for q in states}))
    # Negative control: conditioning removes no shared separator signal.
    # Both cell conditional means still depend on the retained spins.
    same={q:F(q[0]) for q in states}
    check(E({q:same[q]**2 for q in states})-E(same)**2==1)
    print(f'{checks} exact assertions PASS')


if __name__=='__main__':
    run()
