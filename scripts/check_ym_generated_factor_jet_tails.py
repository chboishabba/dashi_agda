#!/usr/bin/env python3
"""Exact finite controls of conditional log jets and joint factor energy budgets.
Not a continuous Wilson integral or a connected cluster majorant.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt, comb
from random import Random


def partitions(mask):
    if not mask:
        yield ()
        return
    bit = mask & -mask
    rest = mask ^ bit
    s = rest
    while True:
        for p in partitions(rest ^ s):
            yield (bit | s,) + p
        if not s:
            break
        s = (s - 1) & rest


def mul(a, b, n):
    out = [F(0)] * (1 << n)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if x and y and not (i & j):
                out[i | j] += x * y
    return out


def series(a, n, log):
    # Constant-free input, nilpotent in the square-free labelled variables.
    p = [F(1)] + [F(0)] * ((1 << n) - 1)
    out = [F(0 if log else 1)] + [F(0)] * ((1 << n) - 1)
    for k in range(1, n + 1):
        p = mul(p, a, n)
        c = F((-1)**(k-1), k) if log else F(1, factorial(k))
        out = [x+c*y for x,y in zip(out,p)]
    return out


def cumulant(weights, values):
    n = len(values)
    ans = F(0)
    for p in partitions((1 << n)-1):
        term = F((-1)**(len(p)-1)*factorial(len(p)-1))
        for b in p:
            term *= sum(w * prod(v[i] for i in range(n) if b >> i & 1)
                        for w,v in zip(weights, zip(*values)))
        ans += term
    return ans


def prod(xs):
    v = F(1)
    for x in xs:
        v *= x
    return v


def ceil_log2(x):
    k=0
    while F(2)**k < x:
        k += 1
    return k


def main():
    rng=Random(369); jets=0; tails=0; joint=0
    for n in range(1,6):
        P=list(partitions((1<<n)-1))
        # A safe Bell/cumulant coefficient bound when each action jet is <=
        # (1+energy)^(blocksize/2).  Use integer ceiling for exact controls.
        B=sum(sum(factorial(len(q)-1) for q in partitions((1<<len(p))-1)) for p in P)
        for _ in range(20):
            E=[rng.randrange(21) for i in range(4)]
            w=[F(rng.randrange(1,8)) for i in E]; w=[x/sum(w) for x in w]
            A=[[F(0)]+[F(rng.randrange(-isqrt((1+e)**b.bit_count()),isqrt((1+e)**b.bit_count())+1)) for b in range(1,1<<n)] for e in E]
            Z=[sum(wi*v for wi,v in zip(w,col)) for col in zip(*(series([-v for v in a],n,False) for a in A))]
            assert Z[0]==1
            Z[0]=0
            exact=-series(Z,n,True)[-1]
            bell=sum((-1)**(len(p)+1)*cumulant(w,[[a[b] for a in A] for b in p]) for p in P)
            assert exact==bell;jets+=1
            k=(n+1)//2
            assert abs(exact)<=B*sum(wi*(1+e)**k for wi,e in zip(w,E));jets+=1
            M=sum(wi*2**e for wi,e in zip(w,E));L=ceil_log2(M)
            # E(1+E)^k <= (1+L)^k E(1+Geom)^k; use an exact
            # finite tail bound through the known finite energy support.
            bound=F((1+L)**k)+sum(F((1+L+j)**k-(L+j)**k,2**j) for j in range(1,max(0,max(E)-L)+1))
            assert sum(wi*(1+e)**k for wi,e in zip(w,E))<=bound;tails+=1
    # Shared retained variable, independent eliminated components only
    # conditional on it. Include deterministic untouched-face energies.
    for _ in range(90):
        m=5; S=3
        ws=[F(rng.randrange(1,8)) for i in range(S)];ws=[x/sum(ws) for x in ws]
        E=[[[rng.randrange(8) for j in range(2)] for i in range(m)] for s in range(S)]
        probs=[[[F(rng.randrange(1,8)) for j in range(2)] for i in range(m)] for s in range(S)]
        for s in range(S):
            for i in range(m):
                if i==0: E[s][i][1]=E[s][i][0]
                p=probs[s][i];probs[s][i]=[x/sum(p) for x in p]
        M=[[sum(p*2**e for p,e in zip(probs[s][i],E[s][i])) for i in range(m)] for s in range(S)]
        for mask in range(1,1<<m):
            ids=[i for i in range(m) if mask>>i&1]
            lhs=sum(ws[s]*prod(M[s][i] for i in ids) for s in range(S))
            rhs=sum(ws[s]*prod(probs[s][i][j]*2**E[s][i][j] for i,j in zip(ids,x)) for s in range(S) for x in product(range(2),repeat=len(ids)))
            assert lhs==rhs;joint+=1
            # Threshold M >= 2^T; exact joint Markov, no unconditional independence.
            for T in (2,4,6):
                prob=sum(ws[s] for s in range(S) if all(M[s][i]>=2**T for i in ids))
                assert prob*2**(T*len(ids))<=lhs;joint+=1
                # Weighted bad-subset bound: use half the exponent budget on
                # weights, half on the large-response test. Squared form avoids roots.
                for bad in (ids,ids[::2]):
                    val=sum(ws[s]*prod(M[s][i] for i in ids) for s in range(S) if all(M[s][i]>=2**T for i in bad))
                    # Test integer budget analogue: weights M and tail M,
                    # using the exact second moment of the same product.
                    second=sum(ws[s]*prod(M[s][i]**2 for i in ids) for s in range(S))
                    assert val*2**(T*len(bad))<=second;joint+=1
    print(f'{jets} exact log-jet controls; {tails} tail-moment controls; {joint} joint conditional factor controls PASS')

if __name__=='__main__':main()
