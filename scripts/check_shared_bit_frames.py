"""DASHI. Physical partition indicators for Brox CP121-X sections 1 and 6.
https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/main/research/intrinsic-comparison/alphabet-descent.md
Classical incidence algebra and Smith invariants. No identification with harmonic ranks.
"""
from itertools import product, combinations, permutations
from sympy import Matrix, ZZ, symbols, cancel
from sympy.matrices.normalforms import smith_normal_form

def canonical(xs):
    seen = {}
    return tuple(seen.setdefault(x, len(seen)) for x in xs)

def meet(x, y):
    return canonical(zip(x, y))

def incidence(x):
    return Matrix([[int(v == i) for i in range(max(x)+1)] for v in x])

def check():
    bits = list(product(range(2), repeat=4))
    partitions = sorted({canonical(x) for x in product(range(4), repeat=4)})
    assert len(partitions) == 15
    frames = [(0,1,2,3),(0,2,1,3),(0,3,1,2)]
    charts = [[bits.index(tuple(x[i] for i in f)) for x in bits] for f in frames]
    def change(i,j):
        return [charts[j][charts[i].index(t)] for t in range(16)]
    for i,j,k in permutations(range(3)):
        assert [change(j,k)[v] for v in change(i,j)] == change(i,k)
    systems = []
    for i,j,k,l in frames:
        family = set()
        for p,q in product(partitions,repeat=2):
            x = canonical((p[2*t[i]+t[j]], q[2*t[k]+t[l]]) for t in bits)
            assert len(set(x)) == len(set(p))*len(set(q))
            family.add(x)
        assert len(family)==225
        systems.append(family)
    shared = set.intersection(*systems)
    assert shared == {canonical(tuple(t[i] for i in axes) for t in bits)
                      for n in range(5) for axes in combinations(range(4),n)}
    allparts = sorted(set.union(*systems))
    assert len(allparts)==643
    ranks = {}
    for x,y in combinations(allparts,2):
        # The row graph of the signed concatenation is bipartite.
        parent = list(range(max(x)+max(y)+2))
        def root(v):
            while parent[v]!=v:
                v=parent[v]
            return v
        for a,b in zip(x,y):
            parent[root(a)] = root(max(x)+1+b)
        r = len(parent)-len({root(v) for v in range(len(parent))})
        ranks[r] = ranks.get(r,0)+1
        assert max(max(x),max(y))+1 <= r <= min(16,max(x)+max(y)+1)
        assert r <= len(set(zip(x,y)))
    # Three genuinely crossed observations. Each is constant on a pair factor.
    triple = [tuple(t[i]^t[j] for t in bits) for i,j in ((0,1),(0,2),(1,2))]
    assert all(x in family for x,family in zip(triple,systems))
    A = Matrix.hstack(*map(incidence,triple))
    diag = [abs(int(x)) for x in smith_normal_form(A,domain=ZZ).diagonal() if x]
    assert diag == [1,1,1,2]
    z = A[:,1]+A[:,3]+A[:,5]
    assert all(int(t)%2==0 for t in z)
    assert all(len(set(meet(x,y)))==4 for x,y in combinations(triple,2))
    # Preserve the actual product x*y. Together with 1,x,y this is saturated.
    x,y,w = [A[:,j] for j in (1,3,5)]
    xy = x.multiply_elementwise(y)
    assert w == x+y-2*xy
    B = Matrix.hstack(A,xy)
    assert [abs(int(t)) for t in smith_normal_form(B,domain=ZZ).diagonal() if t]==[1]*4
    assert sum(ranks.values())==206403
    # Symbolic degree transport in log coordinates, including exact slack.
    n,r,c,h,k = symbols("n r c h k")
    assert cancel((n+2)*(r-h)+c+(n+1)*k -
                  ((n+1)*(k+(1+1/(n+1))*r-c)+(n+2)*(c-h))) == 0
    print(len(allparts),len(shared),sum(ranks.values()),diag)
if __name__ == "__main__":
    check()
