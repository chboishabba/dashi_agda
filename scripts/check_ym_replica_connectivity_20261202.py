from fractions import Fraction as Q
from itertools import product, combinations


def connected(n, edges, mask, x, y):
    seen = {x}
    while True:
        new = seen.union(*(set(e) for j,e in enumerate(edges) if mask >> j & 1 and seen.intersection(e)))
        if new == seen:
            return y in seen
        seen = new


def check(n, edges, seed):
    states = list(product((0,1), repeat=n))
    tables = [{s: Q(1 + ((sum((i+2)*(v+1) for i,v in enumerate(s)) + seed*(j+1) + sum(s)**2*3) % 11), 1+(sum(s)+j+seed)%3) for s in product((0,1), repeat=len(e))} for j,e in enumerate(edges)]
    def w(s):
        z = Q(1)
        for e,t in zip(edges,tables): z *= t[tuple(s[i] for i in e)]
        return z
    weights = {s:w(s) for s in states}
    z = sum(weights.values())
    full = [Q(0)] * (1<<len(edges))
    mass = [Q(0)] * len(full)
    x,y=0,n-1
    for u in states:
        for v in states:
            factors=[]
            for e,t in zip(edges,tables):
                a=tuple(u[i] for i in e); b=tuple(v[i] for i in e)
                p=t[a]*t[b]
                m=min(t[tuple(b[k] if bit[k] else a[k] for k in range(len(e)))]*t[tuple(a[k] if bit[k] else b[k] for k in range(len(e)))] for bit in product((0,1),repeat=len(e)))
                factors.append((m,p-m))
            for mask in range(len(full)):
                f=Q(1)
                for j,pair in enumerate(factors): f *= pair[mask>>j&1]
                mass[mask]+=f
                full[mask]+=f*(u[x]-v[x])*(u[y]-v[y])
    assert sum(mass)==z*z
    cov=sum(w*s[x]*s[y] for s,w in weights.items())/z-sum(w*s[x] for s,w in weights.items())*sum(w*s[y] for s,w in weights.items())/z**2
    assert sum(full)==2*z*z*cov
    for mask,value in enumerate(full):
        if not connected(n,edges,mask,x,y): assert value==0
    conn=sum(m for mask,m in enumerate(mass) if connected(n,edges,mask,x,y))/z**2
    assert 2*abs(cov)<=conn # binary marks have differences at most one
    return 3+sum(not connected(n,edges,m,x,y) for m in range(len(full)))


def main():
    fixtures=[(3,[(0,1),(1,2)]),(4,[(0,1),(1,2),(2,3),(0,3)]),(4,[(0,1,2),(1,2,3)]),(4,[(0,1),(2,3)]),(4,[(0,1,2),(2,3),(0,3)])]
    count=sum(check(n,e,s) for n,e in fixtures for s in range(8))
    # Correlated bad-set envelope: sum all products with a fixed common latent
    # variable, including independent and maximally correlated controls.
    path_checks=0
    for n in range(1,9):
        for a,p,b in [(Q(1,8),Q(1,16),Q(2)),(Q(1,4),Q(1,8),Q(3)),(Q(0),Q(1,3),Q(1))]:
            law={s:p**sum(s)*(1-p)**(n-sum(s)) for s in product((0,1),repeat=n)}
            expect=sum(w*prod(a+b*v for v in s) for s,w in law.items())
            assert expect==(a+b*p)**n
            path_checks+=1
            # Maximal correlation does not satisfy the distinct-site sparse bound.
            common=(1-p)*a**n+p*(a+b)**n
            if n>1: assert common>(a+b*p)**n
            else: assert common==(a+b*p)**n
            path_checks+=1
    print(f'replica exact cancellation / normalization / covariance: {count} PASS')
    print(f'mixed-path envelope and correlated negative controls: {path_checks} PASS')
    print(f'total: {count+path_checks} PASS')


def prod(xs):
    p=Q(1)
    for x in xs: p*=x
    return p

if __name__=='__main__': main()
