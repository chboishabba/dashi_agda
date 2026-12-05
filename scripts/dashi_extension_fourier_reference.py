#!/usr/bin/env python3
"""Exact finite-field reference receiver, not a production FFT or GPU benchmark.

Source donors: TriadicFiniteArithmetic, NonArchimedeanOddCharacterDFTSourceReuseExact,
toe_cyclotomic_butterfly, NS finite Fourier inversion, Monster conductor projectors.
Classical factorization: Cooley-Tukey, Good-Thomas, Rader, Bluestein.
Use a prime scalar field and explicitly supplied exact-order roots.
"""
from math import gcd
from random import Random


def prime_factors(n):
    if n < 1:
        raise ValueError("positive factor required")
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    return out + ([n] if n > 1 else [])


def check_root(z, n, q):
    if q < 2 or prime_factors(q) != [q] or (q-1) % n:
        raise ValueError("prime field with compatible root required")
    if pow(z, n, q) != 1 or any(pow(z, n//p, q) == 1 for p in prime_factors(n)):
        raise ValueError("root lacks exact order")


def direct(x, z, q):
    return [sum(a*pow(z, j*k, q) for j, a in enumerate(x)) % q
            for k in range(len(x))]


def _leaf(x, z, q):
    if len(x) == 3:
        # Same C3 character arithmetic as the existing Eisenstein butterfly,
        # evaluated in the chosen modular scalar image.
        a, b, c = x
        z2 = z*z % q
        return [(a+b+c)%q, (a+z*b+z2*c)%q, (a+z2*b+z*c)%q]
    return direct(x, z, q)


def _selected(x, z, q, ks):
    """Cooley-Tukey extension phase; prune only requested output branches."""
    n = len(x)
    if not ks:
        return {}
    if n == 1:
        return {0: x[0] % q}
    p = prime_factors(n)[0]
    if p == n:
        if len(ks) == n:
            return dict(enumerate(_leaf(x, z, q)))
        return {k: sum(a*pow(z, j*k, q) for j, a in enumerate(x)) % q for k in ks}
    m = n//p
    root_p, root_m = pow(z,m,q), pow(z,p,q)
    branches = {}
    for k in ks:
        branches.setdefault(k%p, []).append(k//p)
    out = {}
    for r, fine in branches.items():
        h = [sum(x[a+m*b]*pow(root_p,r*b,q) for b in range(p)) % q
             * pow(z,r*a,q) % q for a in range(m)]
        out.update({p*k+r:v for k,v in _selected(h,root_m,q,fine).items()})
    return out


def selected(x,z,q,ks):
    n=len(x)
    if not n:
        raise ValueError("empty transform")
    check_root(z,n,q)
    ks=sorted(set(ks))
    if any(k<0 or k>=n for k in ks):
        raise ValueError("frequency outside carrier")
    return _selected(x,z,q,ks)


def fft(x,z,q):
    values=selected(x,z,q,range(len(x)))
    return [values[k] for k in range(len(x))]


def ifft(x,z,q):
    check_root(z,len(x),q)
    inv=pow(len(x),-1,q)
    return [a*inv%q for a in fft(x,pow(z,-1,q),q)]


def crt_fft(x,z,q,m,n):
    """Good-Thomas with explicit CRT input/output maps and local roots."""
    if m*n!=len(x) or min(m,n)<2 or gcd(m,n)!=1:
        raise ValueError("coprime nontrivial factors required")
    check_root(z,m*n,q)
    em=n*pow(n,-1,m)
    en=m*pow(m,-1,n)
    idx=lambda a,b:(a*em+b*en)%(m*n)
    rows=[fft([x[idx(a,b)] for b in range(n)],pow(z,en,q),q) for a in range(m)]
    out=[0]*(m*n)
    for d in range(n):
        col=fft([rows[a][d] for a in range(m)],pow(z,em,q),q)
        for c,value in enumerate(col):
            out[idx(c,d)]=value
    return out


def convolution(x,y,z,q):
    if len(x)!=len(y):
        raise ValueError("cyclic convolution needs equal lengths")
    return ifft([a*b%q for a,b in zip(fft(x,z,q),fft(y,z,q))],z,q)


def rader(x,z,q,g,conv_root):
    p=len(x)
    if p<2 or prime_factors(p)!=[p]:
        raise ValueError("prime length required")
    check_root(z,p,q)
    check_root(conv_root,p-1,q)
    orbit=[pow(g,j,p) for j in range(p-1)]
    if sorted(orbit)!=list(range(1,p)):
        raise ValueError("not a primitive residue generator")
    a=[x[orbit[-j%(p-1)]] for j in range(p-1)]
    b=[pow(z,k,q) for k in orbit]
    c=convolution(a,b,conv_root,q)
    out=[sum(x)%q]+[0]*(p-1)
    for k,v in zip(orbit,c):
        out[k]=(x[0]+v)%q
    return out


def chirp_z(x,A,w,m,L,conv_root,q):
    """W=w^2; linear convolution embedded into a length-L cyclic carrier."""
    n=len(x)
    if min(n,m)<1 or L<n+m-1 or A%q==0 or w%q==0:
        raise ValueError("invalid chirp-Z carrier")
    check_root(conv_root,L,q)
    a=[x[j]*pow(A,-j,q)*pow(w,j*j,q)%q for j in range(n)]+[0]*(L-n)
    b=[0]*L
    for j in range(1-n,m):
        b[j%L]=pow(w,-j*j,q)
    c=convolution(a,b,conv_root,q)
    return [pow(w,k*k,q)*c[k]%q for k in range(m)]


def conductor_projection(x,p,r,q):
    """Conditional expectation onto residue classes mod p^r."""
    n=len(x)
    m=p**r
    if not n or m>n or n%m or p<2 or r<0:
        raise ValueError("incompatible filtration")
    # Reject carriers other than a power of p.
    v=n
    while v%p==0:
        v//=p
    if v!=1 or prime_factors(p)!=[p]:
        raise ValueError("prime-power carrier required")
    inv=pow(n//m,-1,q)
    means=[sum(x[a::m])*inv%q for a in range(m)]
    return [means[i%m] for i in range(n)]


def run_checks():
    rng=Random(369)
    # q=1 mod lcm(2*13, 2*19, 2*27, 2*25, 2*7, 64, 60).
    # Instead select a small prime separately per fixture, no fixed giant field.
    def field(order):
        q=order+1
        while prime_factors(q)!=[q]:
            q+=order
        for a in range(2,q):
            z=pow(a,(q-1)//order,q)
            if pow(z,order,q)==1 and all(pow(z,order//p,q)!=1 for p in prime_factors(order)):
                return q,z
        raise AssertionError("root not found")
    checks=0
    for n in (1,2,3,4,5,6,7,9,12,13,15,18,25,27,36,45,81,125):
        q,z=field(max(2,n))
        if n==1:
            z=1
        x=[rng.randrange(q) for _ in range(n)]
        ref=direct(x,z,q)
        assert fft(x,z,q)==ref
        assert ifft(ref,z,q)==x
        ks=list(range(0,n,3))
        assert selected(x,z,q,ks)=={k:ref[k] for k in ks}
        checks+=3
        for m in range(2,n):
            if n%m==0 and gcd(m,n//m)==1:
                assert crt_fft(x,z,q,m,n//m)==ref
                checks+=1
    for p,d in ((2,4),(3,4),(5,3)):
        n=p**d
        q,z=field(n)
        x=[rng.randrange(q) for _ in range(n)]
        f=fft(x,z,q)
        for r in range(d+1):
            e=conductor_projection(x,p,r,q)
            assert fft(e,z,q)==[v if k%(p**(d-r))==0 else 0 for k,v in enumerate(f)]
            if r:
                prev=conductor_projection(x,p,r-1,q)
                detail=fft([(a-b)%q for a,b in zip(e,prev)],z,q)
                assert detail==[v if k%(p**(d-r))==0 and k%(p**(d-r+1))!=0 else 0 for k,v in enumerate(f)]
                checks+=1
            checks+=1
    for p,g in ((3,2),(5,2),(7,3),(13,2),(19,2),(37,2)):
        order=p*(p-1)
        q,z=field(order)
        x=[rng.randrange(q) for _ in range(p)]
        assert rader(x,pow(z,p-1,q),q,g,pow(z,p,q))==direct(x,pow(z,p-1,q),q)
        checks+=1
    from math import lcm
    for n,m,L in ((3,3,8),(7,7,16),(13,13,32),(9,5,16),(5,9,16),(25,25,64)):
        order=lcm(2*n,L)
        q,z=field(order)
        w=pow(z,order//(2*n),q)
        A=2
        x=[rng.randrange(q) for _ in range(n)]
        got=chirp_z(x,A,w,m,L,pow(z,order//L,q),q)
        assert got==[sum(v*pow(A,-j,q)*pow(w,2*j*k,q) for j,v in enumerate(x))%q for k in range(m)]
        checks+=1
    # Refuse root, padding and generator errors rather than silently substitute.
    q,z=field(12)
    for attempt in (lambda:fft([1]*3,1,q),
                    lambda:crt_fft([1]*9,1,q,3,3),
                    lambda:chirp_z([1]*3,1,z,3,4,z,q),
                    lambda:rader([1]*3,pow(z,4,q),q,1,pow(z,6,q))):
        try:
            attempt()
        except ValueError:
            checks+=1
        else:
            raise AssertionError("invalid plan accepted")
    print("PASS",checks,"exact finite-field checks; no Agda/GPU/performance claim")


if __name__=="__main__":
    run_checks()
