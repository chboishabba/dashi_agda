"""Exact finite diagnostics; not an abc, Szpiro or Skolem proof.
Classical valuation/product formula, Frey curve, CRT and finite state cycles.
DASHI signed SSP lane set from SignedSSPFRACTRANWeaveExact.agda.
Alpöge et al. 2026-12-07 statement release motivates comparison only.
"""
from itertools import combinations_with_replacement
from math import gcd, prod
import sympy as s

P = (2,3,5,7,11,13,17,19,23,29,31,41,47,59,71)
LIMIT = 100000

def smooth(primes, cap):
    out = [1]
    for p in primes:
        out = [a*b for a in out for b in powers(p, cap//a)]
    return sorted(out)

def powers(p, cap):
    b = 1
    while b <= cap:
        yield b
        b *= p

def factor(n):
    vals = []
    for p in P:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        vals.append(e)
    assert n == 1
    return tuple(vals)

def main():
    a,b,X = s.symbols('a b X')
    assert s.expand(s.discriminant(X*(X-a)*(X+b),X)-a*a*b*b*(a+b)**2)==0
    xs = smooth(P,LIMIT); present = set(xs); fac = {n:factor(n) for n in xs}
    count = 0; support = {}; peak = (0,None)
    for a,b in combinations_with_replacement(xs,2):
        c = a+b
        if c>LIMIT or c not in present or gcd(a,b)!=1: continue
        A,B,C = fac[a],fac[b],fac[c]
        x = tuple(i-k for i,k in zip(A,C)); y = tuple(j-k for j,k in zip(B,C))
        for i,j,k,u,v in zip(A,B,C,x,y):
            m=min(0,u,v)
            assert (u-m,v-m,-m)==(i,j,k)
            assert (u!=0 or v!=0)==(i+j+k>0)
        R=prod(p for p,i,j,k in zip(P,A,B,C) if i+j+k)
        assert R==prod(p for p in s.factorint(a*b*c))
        assert prod(p**k for p,k in zip(P,C))==c
        # 2-adic factor 16 belongs to this displayed Frey model, not minimal discriminant.
        D=16*(a*b*c)**2
        assert prod(p**(2*(i+j+k)+4*(p==2)) for p,i,j,k in zip(P,A,B,C))==D
        support.setdefault(R,[]).append((a,b,c)); count+=1
    assert {(1,2,3),(1,8,9)} <= set(support[6])
    # CRT obstruction for u_n=2^n+1, represented by the finite state 2^n mod m.
    def orbit(m):
        st=1; seen={}; zeros=[]
        while st not in seen:
            seen[st]=len(seen)
            if (st+1)%m==0: zeros.append(seen[st])
            st=2*st%m
        assert seen[st]==0
        return len(seen),zeros
    assert orbit(3)==(2,[1]); assert orbit(5)==(4,[2]); assert orbit(15)==(4,[])
    assert not any(n%2==1 and n%4==2 for n in range(4))
    print('SymPy',s.__version__,'smooth integers',len(xs),'primitive triples',count,'distinct radicals',len(support))
    print('radical 6 fibre',support[6]); print('Skolem modular cycles',[(m,orbit(m)) for m in (3,5,15)])
if __name__=='__main__': main()
