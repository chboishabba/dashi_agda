from collections import defaultdict
from math import gcd, isqrt

LIMIT = 16384

def require(condition, message):
    if not condition:
        raise AssertionError(message)

def norm(z):
    return z[0]*z[0] + z[1]*z[1]

def mul(z, w):
    x,y = z
    u,v = w
    return x*u-y*v, x*v+y*u

def primary(z):
    x,y = z
    return y % 2 == 0 and (x+y) % 4 == 1

def divide(z, w):
    x,y = z
    a,b = w
    d = norm(w)
    A,B = x*a+y*b,y*a-x*b
    if A % d or B % d:
        return None
    q = A//d,B//d
    require(mul(w,q) == z and primary(q), ('division',z,w,q))
    return q

fibres = defaultdict(set)
for x in range(-isqrt(LIMIT),isqrt(LIMIT)+1):
    for y in range(-isqrt(LIMIT),isqrt(LIMIT)+1):
        z = x,y
        if norm(z) <= LIMIT and primary(z):
            fibres[norm(z)].add(z)

jacobi = defaultdict(int)
slices = defaultdict(set)
for r in range(isqrt(LIMIT)//2+1):
    for s in range(isqrt(LIMIT)//2+1):
        i,j = (2*r+1)**2,4*s*s
        if i+j > LIMIT:
            continue
        sign = (-1)**(r+s)
        z = sign*(2*r+1),sign*2*s
        slices[i,j] = {z,(z[0],-z[1])}
        jacobi[i+j] += sign*(2*r+1)*(1 if s == 0 else 2)

for N in range(LIMIT+1):
    reconstructed = defaultdict(set)
    for x,y in fibres[N]:
        reconstructed[x*x,y*y].add((x,y))
    for ij, points in reconstructed.items():
        require(points == slices[ij], ('square slice',N,ij))
    require(sum(x for x,y in fibres[N]) == jacobi[N], ('Jacobi real',N))
    require(sum(y for x,y in fibres[N]) == 0, ('Jacobi imaginary',N))

def factor_left(z,m,n):
    if m == 1:
        return (1,0),z
    p = next(d for d in range(2,m+1) if m % d == 0)
    if p % 4 == 1:
        choices = sorted(fibres[p])
    elif p % 4 == 3:
        require(m % (p*p) == 0, ('inert norm ownership',z,m,n,p))
        choices = [(-p,0)]
    else:
        raise AssertionError(('even primary norm',z,m,n,p))
    for w in choices:
        q = divide(z,w)
        if q is not None:
            a,b = factor_left(q,m//norm(w),n)
            return mul(w,a),b
    raise AssertionError(('no descent',z,m,n,p))

pairs = points = 0
for m in range(1,129):
    for n in range(1,129):
        if gcd(m,n) != 1:
            continue
        domain = [(u,v) for u in fibres[m] for v in fibres[n]]
        image = {mul(u,v) for u,v in domain}
        require(len(image) == len(domain), ('injectivity',m,n))
        require(image == fibres[m*n], ('surjectivity',m,n))
        require(jacobi[m*n] == jacobi[m]*jacobi[n], ('multiplicativity',m,n))
        for u,v in domain:
            z = mul(u,v)
            require(factor_left(z,m,n) == (u,v), ('inverse',z,m,n))
            points += 1
        pairs += 1

recurrences = 0
for p in (5,13,17,29,37,41,53,61,73,89,97,101,109,113):
    a,b = min(fibres[p])
    for n in range(LIMIT//(p*p)+1):
        require(jacobi[p*p*n] == 2*a*jacobi[p*n]-p*jacobi[n], ('split recurrence',p,n))
        recurrences += 1
print(f'coefficient norms={LIMIT+1}; nonempty square slices={len(slices)}; coprime pairs={pairs}; exact descent points={points}; split recurrence cases={recurrences}; PASS')
