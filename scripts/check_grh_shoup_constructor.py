"""DASHI research reference of Shoup's prime-power/compositum construction.
Prime p and positive degree d are preconditions. Small-p factorer is not
bit-polynomial for general p. SymPy only checks the independent test oracle.
"""
from math import gcd as int_gcd, isqrt
from check_grh_field_acquisition import factor, trace_one_tower, mpow, mul, divrem, sub, rref


def inflate(f,k):
    g=[0]*((len(f)-1)*k+1)
    for i,c in enumerate(f): g[i*k]=c
    return g


def valuation(n,l):
    k=0
    while n%l==0: n//=l; k+=1
    return k


def minimal_relation(vectors,d,p):
    # Given 1,z,...,z^d as vectors in one ambient carrier, solve for z^d.
    rows=[list(row[:-1])+[-row[-1]%p] for row in zip(*vectors)]
    reduced,piv=rref(rows,p,d)
    assert piv==list(range(d)) and all(not any(r) for r in reduced[d:])
    return [r[-1] for r in reduced[:d]]+[1]


def minpoly(z,g,d,p):
    n=len(g)-1; u=[1]; vs=[]
    for _ in range(d+1):
        vs.append(u+[0]*(n-len(u)))
        u=divrem(mul(u,z,p),g,p)[1]
    return minimal_relation(vs,d,p)


def prime_power(p,l,e):
    assert e>=1
    d=l**e
    if l==p: return trace_one_tower(p,e)[-1]
    if l==2 and p%4==3:
        # Begin with primitive fourth root in F_(p^2), not root -1 in F_p.
        f=[1,0,1]; m=2; j=2
    else:
        # Phi_l has primitive l-th roots; choose a deterministic factor.
        f=min(factor([1]*l,p)); m=len(f)-1; j=1
    k=valuation(p**m-1,l)
    assert j<=k
    while j<k:
        f=min(factor(inflate(f,l),p)); j+=1
        assert len(f)-1==m
    # At full l-primary order, alpha is an l-nonresidue in F_(p^m).
    assert mpow([0,1],(p**m-1)//l,f,p)!=[1]
    if l==2 and p%4==3:
        # Degree 2 from the base field already supplies one power of 2.
        return inflate(f,2**(e-1))
    g=inflate(f,d)
    if m==1: return g
    # Shoup's relative trace of beta to F_(p^d) has exact degree d.
    z=[]; u=[0,1]
    for _ in range(m):
        z=sub(z,[-x for x in u],p)
        u=mpow(u,p**d,g,p)
    assert mpow(z,p**d,g,p)==z and mpow(z,p**(d//l),g,p)!=z
    return minpoly(z,g,d,p)


def compose_coprime(f,g,p):
    a=len(f)-1; b=len(g)-1; assert int_gcd(a,b)==1
    n=a*b
    # Tensor coordinates x^i y^j, i+a*j; multiply by x+y using
    # the two actual monic quotient relations, not a new field guess.
    def advance(v):
        w=[0]*n
        for j in range(b):
            for i in range(a):
                c=v[i+a*j]
                if i+1<a: w[i+1+a*j]+=c
                else:
                    for k in range(a): w[k+a*j]-=c*f[k]
                if j+1<b: w[i+a*(j+1)]+=c
                else:
                    for k in range(b): w[i+a*k]-=c*g[k]
        return [x%p for x in w]
    v=[1]+[0]*(n-1); vs=[]
    for _ in range(n+1): vs.append(v); v=advance(v)
    return minimal_relation(vs,n,p)


def construct(p,d):
    assert d>=1
    if d==1: return [p-1,1]
    m=d; l=2; parts=[]
    while l*l<=m:
        if m%l==0:
            e=valuation(m,l); parts.append(prime_power(p,l,e)); m//=l**e
        l+=1
    if m>1: parts.append(prime_power(p,m,1))
    f=parts[0]
    for g in parts[1:]: f=compose_coprime(f,g,p)
    assert len(f)-1==d
    return f


def main():
    import sympy as S
    X=S.Symbol('X'); count=0; mixed=0; exceptional=0
    for p in (2,3,5,7,11,13,17,19):
        for d in range(1,19):
            f=construct(p,d)
            assert len(f)==d+1 and f[-1]==1
            assert S.Poly.from_list(list(reversed(f)),X,modulus=p).is_irreducible,(p,d,f)
            count+=1
            mixed+=len(S.factorint(d))>1
            exceptional+=p%4==3 and d%2==0
    print(f'PASS constructions={count} mixed_degree={mixed} exceptional_two_lane={exceptional}')


if __name__=='__main__': main()
