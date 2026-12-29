from fractions import Fraction as Q
from itertools import product
from math import prod


def normalized(weights):
    z = sum(weights)
    return [w/z for w in weights]


def tv(p, q):
    return sum(abs(a-b) for a,b in zip(p,q))/2


def solve(a, b):
    a = [list(row)+[v] for row,v in zip(a,b)]
    n = len(a)
    for i in range(n):
        k = next(k for k in range(i,n) if a[k][i])
        a[i],a[k] = a[k],a[i]
        d = a[i][i]
        a[i] = [v/d for v in a[i]]
        for k in range(n):
            if k != i:
                d = a[k][i]
                a[k] = [x-d*y for x,y in zip(a[k],a[i])]
    return [row[-1] for row in a]


def main():
    tilt = compare = control = 0
    # Exact finite conditional tilt and sharp total-variation envelope.
    for base in product(range(1,4),repeat=3):
        p = normalized(list(map(Q,base)))
        for factors in product((Q(1),Q(2),Q(4)),repeat=3):
            q = normalized([x*y for x,y in zip(p,factors)])
            assert tv(p,q) <= Q(1,3); tilt += 1
            for mask in range(8):
                pp = sum(p[i] for i in range(3) if mask>>i&1)
                qq = sum(q[i] for i in range(3) if mask>>i&1)
                assert qq <= 4*pp and pp <= 4*qq; tilt += 1
    assert tv([Q(2,3),Q(1,3)], [Q(1,3),Q(2,3)]) == Q(1,3); tilt += 1
    # Exact two-specification comparison on a chain, with real conditional
    # kernels computed from each full positive Gibbs density.
    n=4; states=list(product((0,1),repeat=n))
    for edges in product((Q(1),Q(6,5),Q(5,4)),repeat=n-1):
        for site in range(n):
            for h in (Q(6,5),Q(3,2)):
                def w(s): return prod(e if s[i]==s[i+1] else Q(1) for i,e in enumerate(edges))
                def v(s): return w(s)*(h if s[site] else 1)
                def kernel(weight,i,s):
                    z=list(s); z[i]=0; a=weight(tuple(z)); z[i]=1; b=weight(tuple(z))
                    return b/(a+b)
                c=[[Q(0) for _ in range(n)] for _ in range(n)]
                b=[]
                for i in range(n):
                    b.append(max(abs(kernel(w,i,s)-kernel(v,i,s)) for s in states))
                    for j in range(n):
                        if i != j:
                            c[i][j]=max(abs(kernel(w,i,s)-kernel(w,i,tuple(1-x if k==j else x for k,x in enumerate(s)))) for s in states)
                # Rational exponential-distance weight 2^d.
                r=max(sum(c[i][j]*2**abs(i-j) for j in range(n)) for i in range(n))
                assert r<1; compare += 1
                d=solve([[Q(i==j)-c[i][j] for j in range(n)] for i in range(n)],b)
                p,q=normalized([w(s) for s in states]),normalized([v(s) for s in states])
                for i in range(n):
                    actual=abs(sum((a-z)*s[i] for a,z,s in zip(p,q,states)))
                    assert actual<=d[i]<=max(b)/(1-r)*Q(1,2**abs(i-site)); compare += 1
                for mask in range(1,1<<n):
                    def f(s): return prod(s[i] for i in range(n) if mask>>i&1)
                    actual=abs(sum((a-z)*f(s) for a,z,s in zip(p,q,states)))
                    assert actual<=sum(d[i] for i in range(n) if mask>>i&1); compare += 1
    # Finite-radius perturbation budget: count each touching interaction once.
    scopes=[({0,1},Q(2,7)),({1,2,3},Q(3,11)),({0,3},Q(5,13)),({2},Q(1,17))]
    row=[sum(v for s,v in scopes if i in s) for i in range(n)]
    for mask in range(1<<n):
        I={i for i in range(n) if mask>>i&1}
        assert sum(v for s,v in scopes if s&I)<=sum(row[i] for i in I); control += 1
    # Exact decimation is not a bare-form assumption: two equal Ising bonds
    # generate a different effective endpoint ratio.
    for e in (Q(2),Q(3),Q(5)):
        aligned=e*e+1; opposite=2*e
        assert aligned/opposite!=e; control += 1
    print('conditional tilt / TV:',tilt,'PASS')
    print('weighted comparison:',compare,'PASS')
    print('scope budget and generated-action negative controls:',control,'PASS')
    print('TOTAL:',tilt+compare+control,'PASS')

if __name__ == '__main__': main()
