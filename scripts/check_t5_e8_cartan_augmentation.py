#!/usr/bin/env python3
"""JMD/DASHI, ChatGPT-assisted: same-Coxeter A4+A4 coordinate weld.
Classical E8/A4 lattice and gluing are prior art, not claimed as new.
Reuse original E8 Cartan and reflections, no alternate root generator.
"""
from collections import Counter, deque
import sympy as s
from exceptional_e8_centralizer_transport import e8_data, U, R

def main():
    gram, reflections, w0 = e8_data()
    G = s.Matrix(gram)
    S = [s.Matrix(f) for f in reflections]
    I = s.eye(8)
    c = I
    for f in S:
        c = f*c
    a, w = c**6, c**10
    assert w == s.Matrix(w0)
    assert a**5 == I and w**3 == I and a*w == w*a
    assert a.T*G*a == G and w.T*G*w == G and G.det() == 1
    H = 2*s.eye(4)
    for i in range(3):
        H[i,i+1] = H[i+1,i] = -1
    b = s.Matrix([-2,-3,-4,-3,-3,-2,-1,-2])
    d = s.Matrix([0,-1,-1,-1,-1,-1,0,0])
    M = s.Matrix.hstack(*[a**k*v for v in (b,d) for k in range(4)])
    K = s.diag(H,H)
    assert M.T*G*M == K and abs(M.det()) == 5 and K.det() == 25
    # Literal cyclic differences e_i-e_(i+1) of a five-position orbit.
    T = s.zeros(4)
    for i in range(3):
        T[i+1,i] = 1
    T[:,3] = -s.ones(4,1)
    assert a*M == M*s.diag(T,T)
    assert T**5 == s.eye(4) and (T-s.eye(4)).det() == 5
    Minv = M.inv()
    P = Minv*w*M
    assert P**3 == I and P.T*K*P == K
    assert P[:4,4:] != s.zeros(4) and P[4:,:4] != s.zeros(4)
    assert all((5*x).q == 1 for x in P)
    roots = {tuple(I[:,0])}
    todo = deque(roots)
    while todo:
        r = s.Matrix(todo.popleft())
        for f in S:
            t = tuple(f*r)
            if t not in roots:
                roots.add(t)
                todo.append(t)
    assert len(roots) == 240 and all((s.Matrix(r).T*G*s.Matrix(r))[0] == 2 for r in roots)
    coset = lambda v: tuple(x%1 for x in v)
    classes = Counter(coset(Minv*s.Matrix(r)) for r in roots)
    g = s.Matrix([s.Rational(i,5) for i in (1,2,3,4,3,1,4,2)])
    assert set(classes) == {coset(k*g) for k in range(5)}
    assert classes[(0,)*8] == 40 and sorted(classes.values()) == [40,50,50,50,50]
    assert all(x.q == 1 for x in M*g)
    assert (g.T*K*g)[0] % 2 == 0
    # The old F3 quotient remains on the same lattice. Index five is
    # invertible mod three, so M preserves the full mod-three information.
    mod3 = lambda z: z.applyfunc(lambda x: int(x)%3)
    assert M.det()%3 != 0
    u, sec = s.Matrix(U), s.Matrix(R)
    A = mod3(u*a*sec)
    assert mod3(u*a*M) == mod3(A*u*M)
    assert mod3(u*w*M) == mod3(u*M)
    print("PASS A4+A4 exact Gram and C5 intertwiner, index 5; roots 40+4*50")
    print("PASS same C3 action mixes blocks, preserves glued metric; F3 quotient commutes")
    print("M =", M.tolist())
    print("5P =", (5*P).tolist())

if __name__ == "__main__":
    main()
