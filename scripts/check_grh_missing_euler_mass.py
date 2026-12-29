"""Exact integer missing-Euler-mass controls, not a kernel proof."""
from sympy import factorint, primerange
from math import prod

N = 512
powers = {p**k: (p,k) for p in primerange(N+1)
          for k in range(1,N.bit_length()) if p**k <= N}

def ilog(p,x):
    k = 0
    while p**(k+1) <= x:
        k += 1
    return k

cases = 0
for q in range(1,129):
    ps = set(factorint(q))
    r = 1
    for x in range(1,N+1):
        if x in powers and powers[x][0] in ps:
            r *= powers[x][0]
        assert r == prod(p**ilog(p,x) for p in ps)
        assert r <= x**len(ps)
        assert 2**len(ps) <= q
        cases += 1
print(f"PASS missing_euler_mass={cases}")
