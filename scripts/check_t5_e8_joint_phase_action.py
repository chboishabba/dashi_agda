#!/usr/bin/env python3
"""JMD/DASHI, ChatGPT-assisted joint-action synthesis, not intrinsic E8 recognition.
Uses the existing DASHI E8 centralizer producer (classical Coxeter/Weyl data).
Myo Oo/Maya AI is an external comparison; artwork credited u/enilder648 is
geometric inspiration, not a root-system derivation. No consciousness claim.
"""
from itertools import product
from collections import deque
import numpy as np
from exceptional_e8_centralizer_transport import e8_data, U, R, J

def main():
    G, S, w = e8_data()
    I = np.eye(8, dtype=int)
    c = I
    for s in S:
        c = s @ c
    a = np.linalg.matrix_power(c, 6)
    assert np.array_equal(w, np.linalg.matrix_power(c, 10))
    A = U @ a @ R % 3
    assert np.array_equal(U @ a % 3, A @ U % 3)
    assert np.array_equal(A.T @ J @ A % 3, J)
    assert np.array_equal(np.linalg.matrix_power(a, 5), I)
    assert np.array_equal(np.linalg.matrix_power(w, 3), I)
    assert np.array_equal(a @ w, w @ a)
    key = lambda v: tuple(map(int, v))
    rot = lambda x: x[1:] + x[:1]
    neg = lambda x: tuple(-z % 3 for z in x)
    shift = lambda x,k: tuple((z+k)%3 for z in x)
    center = lambda x: shift(x,-2*sum(x))
    X = list(product(range(3),repeat=5))
    Q = {center(x) for x in X}
    zero = (0,)*5
    Q.remove(zero)
    assert len(Q)==80
    assert all(sum(q)%3==0 for q in Q)
    v = center((1,0,0,0,0))
    B = np.array([v,rot(v),rot(rot(v)),rot(rot(rot(v)))]).T
    base = np.eye(4,dtype=int)[:,0]
    C = np.column_stack([np.linalg.matrix_power(A,k)@base%3 for k in range(4)])
    L = {key(B@b%3):key(C@b%3) for b in product(range(3),repeat=4)}
    assert len(L)==len(set(L.values()))==81
    assert all(L[rot(q)]==key(A@L[q]%3) for q in Q)
    assert all(L[neg(q)]==neg(L[q]) for q in Q)
    roots = {key(I[:,0])}
    todo = deque(roots)
    while todo:
        x = todo.popleft()
        for s in S:
            y = key(s@x)
            if y not in roots:
                roots.add(y)
                todo.append(y)
    assert len(roots)==240
    assert all(np.array(r)@G@r==2 for r in roots)
    fib = {}
    for r in roots:
        fib.setdefault(key(U@r%3),[]).append(r)
    assert len(fib)==80 and {len(v) for v in fib.values()}=={3}
    assert (0,0,0,0) not in fib
    sgn, rbase = {}, {}
    reps = 0
    for q in sorted(Q):
        if q in sgn:
            continue
        reps += 1
        r = min(fib[L[q]])
        z = q
        for _ in range(5):
            assert z not in sgn and neg(z) not in sgn
            sgn[z]=1
            sgn[neg(z)]=-1
            rbase[z]=r
            rbase[neg(z)]=tuple(-t for t in r)
            z=rot(z)
            r=key(a@r)
        assert z==q
    assert reps==8
    F = {x:key(np.linalg.matrix_power(w,(2*sum(x)*sgn[center(x)])%3)@rbase[center(x)])
         for x in X if center(x)!=zero}
    phase = lambda x: shift(x,sgn[center(x)])
    assert len(F)==len(set(F.values()))==240 and set(F.values())==roots
    assert all(F[rot(x)]==key(a@r) and F[neg(x)]==tuple(-t for t in r)
               and F[phase(x)]==key(w@r) and key(U@r%3)==L[center(x)]
               for x,r in F.items())
    assert all(neg(shift(x,1))!=shift(neg(x),1) for x in F)
    assert all(phase(neg(x))==neg(phase(x)) and phase(rot(x))==rot(phase(x)) for x in F)
    print("PASS 240 root bijection; 240 joint C5/C2/C3/quotient checks; 240 uniform shift obstructions; 8 quotient C10 orbits")

if __name__ == "__main__":
    main()
