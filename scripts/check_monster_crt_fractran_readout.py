"""Independent integer referee, not the FRACDASH native engine.
JMD Monster-CRT codec; classical CRT and Conway FRACTRAN; DASHI readout weld.
"""
from math import gcd, prod
from random import Random

P = [2,3,5,7,11,13,17,19,23,29,31,41,47,59,71]
K = [46,20,9,6,2,3,1,1,1,1,1,1,1,1,1]
Q = [p**k for p,k in zip(P,K)]
M = prod(Q)
W = [(M//q)*pow(M//q,-1,q) for q in Q]

def split(n,p):
    assert n > 0
    e = 0
    while n%p == 0:
        n //= p
        e += 1
    return e,n

def encode(n):
    return [(e,u%q) for p,q in zip(P,Q) for e,u in [split(n,p)]]

def read(s):
    return [pow(p,e,q)*u%q for p,q,(e,u) in zip(P,Q,s)]

def join(r):
    return sum(x*w for x,w in zip(r,W))%M

def step(s,a,b):
    z = []
    for p,q,(e,u) in zip(P,Q,s):
        al,A = split(a,p)
        be,B = split(b,p)
        assert e >= be
        z.append((e+al-be,u*A*pow(B,-1,q)%q))
    return z

def deferred(s,delta,cofactor_ratio=(1,1)):
    """All selected denominators supported on P; outside numerator units
    are retained as a ratio, not silently dropped. Guard authority external."""
    A,B = cofactor_ratio
    out = []
    for i,(p,q,(e,u)) in enumerate(zip(P,Q,s)):
        ee = e+delta[i]
        assert ee >= 0
        uu = u*A*pow(B,-1,q)%q
        for j,r in enumerate(P):
            if j != i:
                uu = uu*pow(r,delta[j],q)%q
        out.append((ee,uu))
    return out

def main():
    rng = Random(369)
    steps = checks = 0
    for _ in range(256):
        n = rng.randrange(1,2**176)
        initial = encode(n)
        s = initial
        delta = [0]*len(P)
        outside = 1
        for _ in range(32):
            rules = [(rng.randrange(1,100),rng.choice(P)**rng.randrange(0,4)) for _ in range(5)] + [(rng.choice(P),1)]
            rules = [(a//gcd(a,b),b//gcd(a,b)) for a,b in rules]
            i = next(i for i,(a,b) in enumerate(rules) if n%b == 0)
            j = next(j for j,(a,b) in enumerate(rules) if all(e>=split(b,p)[0] for p,(e,u) in zip(P,s)))
            assert i == j
            a,b = rules[i]
            n = n*a//b
            s = step(s,a,b)
            rem = a
            for j,p in enumerate(P):
                al,rem = split(rem,p)
                delta[j] += al-split(b,p)[0]
            outside *= rem
            expected = encode(n)
            for pair,want,r,q in zip(s,expected,read(s),Q):
                assert pair == want and r == n%q
                checks += 2
            assert join(read(s)) == n%M
            assert deferred(initial,delta,(outside,1)) == s
            steps += 1
    for p,k,q in zip(P,K,Q):
        for d in range(1,5):
            n = p**d
            m = n+p**max(k,d)
            assert n%q == m%q and n%p**d == m%p**d == 0
            assert (n//p**d)%q != (m//p**d)%q
            # Even one digit less than k+d is insufficient.
            m = n+p**(k+d-1)
            assert n%(p**(k+d-1)) == m%(p**(k+d-1))
            assert (n//p**d)%q != (m//p**d)%q
            for j in range(1,9):
                x = p**d*j
                assert (x%(q*p**d))//p**d == x//p**d%q
    # Full Monster modulus collision (not two inputs inside the 22-byte range).
    assert 3%M == (3+M)%M and (3//3)%M != ((3+M)//3)%M
    print(f'PASS: {steps} priority, {checks} lane, {steps} CRT, {steps} deferred, 120 collision, 480 lift checks')

if __name__ == '__main__':
    main()
