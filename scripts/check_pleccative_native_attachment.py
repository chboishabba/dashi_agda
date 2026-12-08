from fractions import Fraction as Q
from itertools import product, permutations

R = ((1, 0), (0, 1), (-1, -1))

def ray(i, n):
    return tuple(n * t for t in R[i])

def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))

def coarse(x):
    a, b = x
    v = (a, b, 0)
    i, j, k = sorted(range(3), key=v.__getitem__)
    return ray(k, v[k] - v[j])

def norm(x):
    a, b = x
    return a*a - a*b + b*b

def raw_add(i, j, m, n):
    if i == j:
        return i, m+n
    if m <= n:
        return j, n-m
    return i, m-n

def read(pair):
    return ray(pair[0], Q(pair[1]))

count = 0
for i, j in permutations(range(3), 2):
    for p, q in product((Q(k, 7) for k in range(18)), repeat=2):
        u, v = ray(i,p), ray(j,q)
        x = sub(u,v)
        assert coarse(x) == u and coarse(sub((0,0),x)) == v
        assert norm(x) == p*p+p*q+q*q
        count += 1
print('PASS', count, 'six-chamber reverse and norm instances')
seen = {}
count = 0
for i,j,m,n in product(range(3),range(3),range(25),range(25)):
    x,y = ray(i,Q(m)),ray(j,Q(n))
    out = raw_add(i,j,m,n)
    assert read(out) == coarse(tuple(a+b for a,b in zip(x,y)))
    assert out[1]%2 == (m+n)%2
    a,b = x;c,d=y
    assert read(((i+j)%3,m*n)) == (a*c-b*d,a*d+b*c-b*d)
    assert (m*n)%2 == (m%2)*(n%2)
    if x in seen: assert seen[x] == m
    seen[x] = m
    count += 1
print('PASS',count,'integral source addition, product and parity pairs;',len(seen),'distinct exact ray values')
