"""TG131 SP1–7. See Docs/physics/YMClayP408CutPressure20261214.md.
Free-box strategy after Chatterjee DOI 10.1016/j.jfa.2016.04.032.
Finite geometry, matrix and likelihood controls only.
"""
import itertools as it
from collections import Counter
import numpy as np
import sympy as sp


def tree_box(sides):
    dims = range(4)
    def step(x, i):
        return tuple(v + (j == i) for j, v in enumerate(x))
    def path(x):
        return [i for i in dims for _ in range(x[i])]
    def edges(word):
        x = (0,)*4
        for i in word:
            yield (x, i)
            x = step(x, i)
    def face(x, i, j):
        return Counter({(x,i):1, (step(x,i),j):1, (x,j):-1, (step(x,j),i):-1})
    vertices = list(it.product(*map(range, sides)))
    tree = {e for x in vertices for e in edges(path(x))}
    assert len(tree) == len(vertices)-1
    chords = [(x,i) for x in vertices for i in dims
              if x[i]+1 < sides[i] and (x,i) not in tree]
    for x, i in chords:
        word = path(x)+[i]
        target = Counter(edges(word))
        target.subtract(edges(path(step(x,i))))
        fill = set()
        pos = len(word)-1
        while pos and word[pos-1] > i:
            j = word[pos-1]
            y = tuple(word[:pos-1].count(k) for k in dims)
            square = (y,j,i)
            assert square not in fill
            fill.add(square)
            target.subtract(face(*square))
            word[pos-1], word[pos] = i, j
            pos -= 1
        assert word == path(step(x,i)) and not any(target.values())
        assert len(fill) <= 3*(max(sides)-1)
    return len(chords)


def pressure(rng):
    for _ in range(80):
        c = rng.normal(size=(18, 9))
        weights = rng.uniform(-1,1,18)
        s = rng.uniform(-.5,.5)
        q = c.T@((1-s*weights[:,None])*c)
        d = c.T@(weights[:,None]*c)
        relative = np.linalg.solve(q,d)
        assert 0 <= np.trace(relative@relative) <= 4*9+1e-10
        a = rng.normal(size=(6,6))
        k = a.T@a + np.eye(6)
        k /= np.linalg.norm(k)
        mult = np.diag(np.exp(rng.normal(size=6)))
        for t in [2,4,6,10]:
            kt = np.linalg.matrix_power(k,t)
            one = np.trace(mult@kt)/np.trace(kt)
            all_times = np.trace(np.linalg.matrix_power(mult@k,t))/np.trace(kt)
            assert one**t <= all_times*(1+1e-10)


def likelihood(rng):
    # Positive finite channels with nonuniform prior and integration reference.
    for _ in range(120):
        mu = rng.dirichlet(np.ones(7))
        ref = rng.dirichlet(np.ones(12))
        l = np.exp(rng.normal(size=(7,12))*rng.uniform(.01,2))
        l /= (l@ref)[:,None]
        p = mu@l
        f = rng.normal(size=7)
        f -= mu@f
        h = (mu*f)@l
        n = mu@(f*f)
        pair = (l*ref)@l.T
        triple = np.einsum("ij,kj,mj,j->ikm", l,l,l,ref)
        row = np.max(abs(pair-1)@mu)
        denom = l@(ref*(p-1)**2)
        np.testing.assert_allclose(denom, (triple@mu)@mu-2*pair@mu+1, atol=1e-10)
        assert ref@(h*h) <= n*row+1e-10
        assert ref@(h*h/p) <= (2*row+4*max(denom))*n+1e-10


def symbolic():
    a,u,v,m = sp.symbols("a u v m")
    for xs in [(a,), (a,u), (a,u,v)]:
        k = len(xs)
        log_ratio = ((sum(xs)-(k-1)*m)**2-sum(x*x for x in xs)+(k-1)*m*m)/2
        assert sp.expand(log_ratio-sum((x-m)*(y-m) for x,y in it.combinations(xs,2))) == 0
    assert sp.Rational(1,25)-sp.Rational(1,24) == -sp.Rational(1,600)


if __name__ == "__main__":
    symbolic()
    rng = np.random.default_rng(131)
    print("SP6 symbolic and power slack PASS", flush=True)
    print("SP2 distinct signed fillings PASS", sum(tree_box(s) for s in
          it.product(range(2,5),repeat=4)), flush=True)
    pressure(rng)
    print("80 determinant and 320 slice transfer checks PASS", flush=True)
    likelihood(rng)
    print("120 pair/triple denominator trials PASS", flush=True)
