"""DASHI research reference: bounded Berlekamp separator and signed pair geometry.
OpenAI, Deterministic Polynomial Factorization over Prime Fields (Oct 4 2026),
Prop 2.3 and Lemma 9.1. Prime p is a precondition; no unknown-root oracle.
Not a complete large-characteristic factorer: odd regular tournaments may hold.
"""
from itertools import combinations
from check_grh_field_acquisition import trim, sub, mul, divrem, gcd, mpow, kernel_basis, factor, monic
from check_grh_shoup_constructor import minpoly


def add(a,b,p):
    return sub(a,[-c for c in b],p)


def deriv(f,p):
    return trim([i*f[i] for i in range(1,len(f))],p)


def separating_element(f,p):
    """Squarefree monic f. Return element and its split minimal polynomial."""
    bs=kernel_basis(f,p); r=len(bs)
    if r==1: return [0],[0,1]
    assert p>r**3
    for t in range(r**3+1):
        b=[]
        for v in reversed(bs): b=add([t*x for x in b],v,p)
        # minpoly requires full rank, not an inferred separation receipt.
        try: h=minpoly(b,f,r,p)
        except AssertionError: continue
        if gcd(h,deriv(h,p),p)==[1]: return b,h
    raise AssertionError('separating-element bound violated')


def evalmod(s,b,f,p):
    u=[]
    for c in reversed(s): u=add(divrem(mul(u,b,p),f,p)[1],[c],p)
    return u


def split_even_or_hold(f,p,u):
    """Totally split monic squarefree f, p>degree, u full 2-primary generator.
    Returns proper monic divisor or None (possible only for odd degree).
    No roots enumerated. Tensor rows are coefficients in the first variable.
    """
    n=len(f)-1; assert n>=2 and p>n and p%2
    assert gcd(f,deriv(f,p),p)==[1] and mpow([0,1],p,f,p)==[0,1]
    t=p-1;s=0
    while t%2==0: t//=2;s+=1
    assert pow(u,1<<s,p)==1 and pow(u,1<<(s-1),p)==p-1
    def zero(): return [[0]*n for _ in range(n)]
    def plus(a,b,k=1): return [[(a[i][j]+k*b[i][j])%p for j in range(n)] for i in range(n)]
    def scale(a,k): return [[k*x%p for x in row] for row in a]
    one=zero();one[0][0]=1
    delta=zero();delta[1][0]=1;delta[0][1]=p-1
    def times(a,b):
        c=[[0]*(2*n-1) for _ in range(2*n-1)]
        for i in range(n):
            for j in range(n):
                if a[i][j]:
                    for k in range(n):
                        for l in range(n):
                            c[i+k][j+l]=(c[i+k][j+l]+a[i][j]*b[k][l])%p
        for i in range(2*n-2,n-1,-1):
            for k in range(n):
                for j in range(2*n-1): c[i-n+k][j]=(c[i-n+k][j]-f[k]*c[i][j])%p
        return [divrem(row,f,p)[1]+[0]*(n-len(divrem(row,f,p)[1])) for row in c[:n]]
    def power(a,k):
        v=one
        while k:
            if k&1:v=times(v,a)
            k>>=1
            if k:a=times(a,a)
        return v
    e=power(delta,p-1); h=power(delta,t)
    # On off-diagonal coordinates h=u^j. Extract all low-to-high digits
    # simultaneously. The diagonal stays zero; no discrete-log enumeration.
    for k in range(s):
        bit=scale(plus(e,power(h,1<<(s-1-k)),-1),pow(2,-1,p))
        h=times(h,plus(e,bit,pow(u,-(1<<k),p)-1))
    assert h==e
    orientation=plus(e,bit,-1)  # high digit zero, off diagonal
    # Trace over second component via Newton sums, degrees 0..n-1.
    sums=[n%p]
    for k in range(1,n):
        sums.append((-sum(f[n-i]*sums[k-i] for i in range(1,k))-k*f[n-k])%p)
    score=trim([sum(v*w for v,w in zip(row,sums))%p for row in orientation],p)
    for j in range(n):
        g=gcd(f,sub(score,[j],p),p)
        if 1<len(g)<len(f): return g
    assert n%2==1
    return None


def partial_factor(f,p,u):
    """Return (known irreducibles, unresolved pieces), both with multiplicities.
    Input nonzero; monic normalization excludes the original leading scalar.
    No exponential scan when p>r^3. A hold is not an irreducibility result.
    """
    f=monic(trim(f,p),p); assert f
    if len(f)==1:return [],[]
    d=deriv(f,p)
    if not d:
        known,held=partial_factor(f[::p],p,u)
        return known*p,held*p
    g=gcd(f,d,p)
    if g!=[1]:
        q,r=divrem(f,g,p);assert not r
        a,b=partial_factor(g,p,u);c,d=partial_factor(q,p,u)
        return a+c,b+d
    r=len(kernel_basis(f,p))
    if r==1:return [f],[]
    if p<=r**3:return factor(f,p),[]
    b,h=separating_element(f,p)
    s=split_even_or_hold(h,p,u)
    if s is None:return [],[f]
    g=gcd(f,evalmod(s,b,f,p),p)
    assert 1<len(g)<len(f)
    q,rem=divrem(f,g,p);assert not rem
    a,b=partial_factor(g,p,u);c,d=partial_factor(q,p,u)
    return a+c,b+d


def primary_generator(p,z):
    assert pow(z,(p-1)//2,p)==p-1
    t=p-1
    while t%2==0:t//=2
    return pow(z,t,p)


def main():
    import sympy as S
    X=S.Symbol('X')
    def sp(a,p): return S.Poly.from_list(list(reversed(a)),X,modulus=p)
    def split_poly(roots,p):
        f=[1]
        for x in roots:f=mul(f,[-x,1],p)
        return f
    cases=0;odd_holds=0;separators=0;driver=0;complete=0
    for p in (7,17,97,257,65537,2305843009213693951):
        z=next(z for z in range(2,100) if pow(z,(p-1)//2,p)==p-1)
        u=primary_generator(p,z)
        for n in range(2,min(6,p-1)+1):
            for roots in list(combinations(range(min(8,p)),n))[:5]:
                f=split_poly(roots,p);g=split_even_or_hold(f,p,u)
                if g is None:odd_holds+=1;assert n%2
                else: assert 1<len(g)<len(f) and not divrem(f,g,p)[1]
                cases+=1
                # Test the complete recursive status contract including multiplicity.
                F=mul(f,f,p) if n%2==0 else f
                known,held=partial_factor(F,p,u);rec=[1]
                for h0 in known+held:rec=mul(rec,h0,p)
                assert rec==F and all(sp(h0,p).is_irreducible for h0 in known)
                complete+=not held;driver+=1
        if p>4**3:
            # Actual mixed-degree factors, not only split input.
            irr=[int(x)%p for x in reversed(next(S.Poly(X**2-c,X,modulus=p) for c in range(2,100) if S.Poly(X**2-c,X,modulus=p).is_irreducible).all_coeffs())]
            f=mul(split_poly([0,1,2],p),irr,p)
            b,h=separating_element(f,p)
            assert len(h)==5 and mpow([0,1],p,h,p)==[0,1] and gcd(h,deriv(h,p),p)==[1]
            # Oracle factors h only for the regression, not separator acquisition.
            parts=[]
            for s,_ in sp(h,p).factor_list()[1]:
                coeff=[int(c)%p for c in reversed(s.all_coeffs())]
                parts.append(gcd(f,evalmod(coeff,b,f,p),p))
            assert all(sp(g,p).is_irreducible for g in parts)
            rec=[1]
            for g in parts:rec=mul(rec,g,p)
            assert rec==f;separators+=1
    assert split_even_or_hold(split_poly([0,1,3],7),7,primary_generator(7,3)) is None
    print(f'PASS signed_pair_cases={cases} odd_holds={odd_holds} mixed_separators={separators} regular_control=1 driver={driver} complete={complete}')


if __name__=='__main__':main()
