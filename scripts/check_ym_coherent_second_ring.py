"""P.65 exact second-ring incidence, Wick pairing and separator controls.
No interacting continuous Wilson integration or physical spectral acceptance.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product


def run():
    count = 0
    def check(ok):
        nonlocal count
        assert ok
        count += 1
    # All four original Wilson directions; spatial and full marks.
    for L in ((10,10,10,10), (10,12,14,16)):
        def shift(x,j,s):
            y=list(x); y[j]=(y[j]+s)%L[j]; return tuple(y)
        def arms(e,axes):
            x,i=e
            for j in axes:
                if j==i: continue
                for s in (-1,1):
                    y=shift(x,j,s); t=x if s==1 else y
                    yield ((t,j),s),((y,i),1),((shift(t,i,1),j),-s)
        def corrected(e,arm):
            q=defaultdict(F)
            for l,s in arm: q[l]+=s
            q[e]-=1
            j=arm[1][0]
            for other in arms(j,range(4)):
                for l,s in other: q[l]+=F(s,6)
                q[j]-=F(1,6)
            return dict(q)
        for axes in (range(3),range(4)):
            for i in axes:
                for j in axes:
                    if i==j: continue
                    for x in ((0,0,0,0),tuple(n-1 for n in L),(1,2,3,4)):
                        e=(x,i); u=(shift(x,j,-2),i); v=(shift(x,j,2),i)
                        rows=[corrected(e,a) for a in arms(e,axes)]
                        M=len(rows)
                        check(u!=v)
                        check(sum(q.get(u,0)!=0 for q in rows)==1)
                        check(sum(q.get(v,0)!=0 for q in rows)==1)
                        check(sum(q.get(u,0) for q in rows)==F(1,6))
                        check(sum(q.get(v,0) for q in rows)==F(1,6))
                        # Wick score pairing: -E[score_u score_v Q],
                        # Cov(score_u, curvature(f)) = (d* f)_u.
                        b=-sum((a.get(u,0)-c.get(u,0))*(a.get(v,0)-c.get(v,0)) for a,c in combinations(rows,2))/M
                        check(b==F(1,M*36))
                        # Parallel dependency offsets: centre and second ring;
                        # use raw dependencies, not cancellation in the stencil.
                        dep={x}
                        for arm in arms(e,axes):
                            for l,s in arm:
                                if l[1]==i: dep.add(l[0])
                            for other in arms(arm[1][0],range(4)):
                                for l,s in other:
                                    if l[1]==i: dep.add(l[0])
                        offsets={tuple((y[k]-x[k])%L[k] for k in range(4)) for y in dep}
                        candidates={tuple((u[0][k]-z[k])%L[k] for k in range(4)) for z in offsets}
                        both={f for f in candidates if tuple((v[0][k]-f[k])%L[k] for k in range(4)) in offsets}
                        check(both=={x})
                        check(sum(u[0])%2==sum(v[0])%2==sum(x)%2)
    # Exact translated padded separator fractions, nondivisible sides.
    for L in range(7,24):
        for b in range(2,L//2+1):
            planes=tuple(range(0,L,b))
            for r in range(0,5):
                for x in (0,1,L-1):
                    hits=sum(any((x-s+t)%L in planes for t in range(-r,r+1)) for s in range(L))
                    check(F(hits,L)<=min(F(1),F((2*r+1)*len(planes),L)))
    # Exact independent-colour pair frame and projected residual on a
    # positive correlated finite fixture, not Wilson Haar integration.
    states=list(product((-1,1),repeat=5))
    p={s:F(2)**(s[0]*sum(s[1:])) for s in states}
    Z=sum(p.values()); p={s:w/Z for s,w in p.items()}
    def E(f): return sum(p[s]*f(s) for s in states)
    pairs=((1,2),(2,3),(3,4))
    # conditional means given s[0] are 3/5*s[0].
    h=[lambda s,u=u,v=v:(s[u]-F(3,5)*s[0])*(s[v]-F(3,5)*s[0]) for u,v in pairs]
    for i,j in product(range(3),repeat=2):
        check(E(lambda s:h[i](s)*h[j](s))==(F(16,25)**2 if i==j else 0))
    for alpha in product(range(-2,3),repeat=3):
        def source(s): return sum(a*(h_i(s)+s[0]) for a,h_i in zip(alpha,h))
        var=E(lambda s:source(s)**2)-E(source)**2
        check(var>=F(16,25)**2*sum(a*a for a in alpha))
        check(E(lambda s:(source(s)-sum(alpha)*s[0])**2)==F(16,25)**2*sum(a*a for a in alpha))
    print(f'{count} exact assertions PASS')


if __name__=='__main__':
    run()
