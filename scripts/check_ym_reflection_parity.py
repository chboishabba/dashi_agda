"""Exact finite checks for TG144; not continuous Wilson integration."""
from fractions import Fraction as F
from itertools import product

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1


def norm(x):
    return sum(z*z for z in x.values())


def adj(x):
    return {(i,j): x[j,i] for i,j in x}


def parity(x, sign):
    a = adj(x)
    return {k: (z+sign*a[k])/2 for k,z in x.items()}


for lam, b, m, seed in product(((F(1), F(4,5), F(1,3)), (F(1), F(9,10), F(9,10)), (F(1), F(99,100), F(1,2))), (2,4,6), range(1,6), range(1,8)):
    ij = list(product(range(len(lam)), repeat=2))
    h = {(i,j): F(((i+j+1)*seed+i*j)%7-3, 3) for i,j in ij}
    c = {(i,j): (lam[i]**b-lam[j]**b)/(lam[i]**b+lam[j]**b) for i,j in ij}
    s = {(i,j): lam[i]**b+lam[j]**b for i,j in ij}
    def contrast(u,v):
        return {(i,j): lam[i]**(u+b//2)*lam[j]**(v+b//2)*(lam[j]**b-lam[i]**b)*h[i,j] for i,j in ij}
    def C(x):
        return {k: c[k]*z for k,z in x.items()}
    def S(x):
        return {k: s[k]*z for k,z in x.items()}
    x0 = contrast(m,m)
    if not norm(x0):
        continue
    q0 = norm(C(x0))/norm(x0)
    for d in range(-m,m+1):
        x = contrast(m+d,m-d)
        xm, xp = parity(x,-1), parity(x,1)
        check(norm(x)==norm(xm)+norm(xp))
        check(norm(C(x))==norm(C(xm))+norm(C(xp)))
        check(2*norm(xm)>=norm(x))
        check(norm(C(xm))>=q0*norm(xm))
        check(norm(C(xp))>=q0*norm(xp))
        check(norm(C(x))>=q0*norm(x))
        check(parity(C(xm),1)==C(xm))
        check(parity(C(xp),-1)==C(xp))
        z = {k:F((k[0]+2*k[1]+seed)%5-2) for k in ij}
        zp, zm = parity(z,1), parity(z,-1)
        check(norm(S(z))==norm(S(zp))+norm(S(zm)))
        check(sum(S(zm)[k]*C(xm)[k] for k in ij)==0)
        # Exact reflected dual numerator preserves the even test only.
        check(sum(S(z)[k]*C(xm)[k] for k in ij)==sum(S(zp)[k]*C(xm)[k] for k in ij))
        # Orthogonal endpoint projections selecting unordered pairs commute with adjoint.
        P = lambda y: {k: val if sum(k)%2==0 else F(0) for k,val in y.items()}
        check(P(parity(x,-1))==parity(P(x),-1))
        check(P(parity(C(x),1))==P(C(xm)))
print(f'{checks} exact rational assertions PASS')
