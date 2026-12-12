"""Full Heisenberg spectral receiver on the ORIGINAL positive-phase C3 butterfly.

Johl Brown / DASHI, ChatGPT-assisted, 2026-12-12.
Classical finite group Fourier: Serre, Terras; preserve #1148 H4 central
intertwiner and Monster3BFiniteSchrodingerHeisenbergActionExact cocycle.
This is an exact Python integration reference, not the native Rust backend.
"""
from fractions import Fraction
from toe_cyclotomic_butterfly import butterfly

def trit_sub(y, x, n):
    return sum(((y//3**j-x//3**j)%3)*3**j for j in range(n))

def conjugate(z):
    a,b=z
    return a-b,-b

def ifft(v,n):
    scale=3**n
    return [tuple(Fraction(t,scale) for t in conjugate(z))
            for z in butterfly([conjugate(z) for z in v],n)]

def forward(f,n):
    """Input index (a*d+b)*3+c; output scalar then two row-major matrices."""
    if n<1 or len(f)!=3**(2*n+1):
        raise ValueError("invalid Heisenberg carrier size")
    d=3**n
    h=[[] for _ in range(3)]
    for j in range(d*d):
        for s,z in enumerate(butterfly(f[3*j:3*j+3],1)):
            h[s].append(z)
    out=[butterfly(h[0],2*n)]
    for s in (1,2):
        p=[butterfly(h[s][a*d:(a+1)*d],n) for a in range(d)]
        out.append([p[trit_sub(y,x,n)][x if s==1 else trit_sub(0,x,n)]
                    for y in range(d) for x in range(d)])
    return out

def inverse(blocks,n):
    d=3**n
    if n<1 or len(blocks)!=3 or any(len(v)!=d*d for v in blocks):
        raise ValueError("invalid Heisenberg block shape")
    h=[ifft(blocks[0],2*n)]
    for s in (1,2):
        p=[[None]*d for _ in range(d)]
        for y in range(d):
            for x in range(d):
                p[trit_sub(y,x,n)][x if s==1 else trit_sub(0,x,n)]=blocks[s][y*d+x]
        h.append([z for row in p for z in ifft(row,n)])
    return [z for j in range(d*d) for z in ifft([v[j] for v in h],1)]

def audit():
    """Standalone exact donor integration check; no native/Agda promotion."""
    from random import Random
    rng=Random(369)
    counts=[]
    for n in (1,2,3):
        f=[(rng.randrange(-3,4),rng.randrange(-3,4)) for _ in range(3**(2*n+1))]
        assert inverse(forward(f,n),n)==f
        counts.append(len(f))
    return counts

if __name__=="__main__":
    print("Exact cyclotomic roundtrip sizes:",audit())
