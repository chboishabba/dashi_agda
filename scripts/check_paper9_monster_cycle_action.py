#!/usr/bin/env python3
"""Exact arithmetic donor: augmented supersingular divisor lattice and T2.
Classical Legendre criterion and modular-polynomial interpretation are inputs.
The chosen integral chart is not an arithmetic identification with ternary sectors.
"""
from functools import reduce
from math import gcd, lcm
import json
import sympy as S
from sympy.matrices.normalforms import smith_normal_decomp
from sympy.polys.matrices import DomainMatrix
from check_paper9_monster_supersingular_atlas import OGG, supersingular


def multiplicities(p, x, js):
    # Phi_2(x,Y), descending coefficients; divide by every known root.
    c = [1, -x*x+1488*x-162000,
         1488*x*x+40773375*x+8748000000,
         x**3-162000*x*x+8748000000*x-157464000000000]
    c = [a % p for a in c]
    out = []
    for y in js:
        m = 0
        while len(c) > 1:
            q = [c[0]]
            for a in c[1:]:
                q.append((a+y*q[-1]) % p)
            if q[-1]:
                break
            c = q[:-1]
            m += 1
        out.append(m)
    assert c == [1] and sum(out) == 3, (p,x,c,out)
    return out


def weight(p, j):
    if p == 2: return 12
    if p == 3: return 6
    return 3 if j == 0 else 2 if j == 1728 % p else 1


def build(p, js):
    n = len(js)
    # Integral chart x = m e0 + sum r_i(e_i-e0).
    D = S.eye(n)
    for i in range(1,n): D[0,i] = -1
    E = S.eye(n)
    for i in range(1,n): E[0,i] = 1
    assert D*E == E*D == S.eye(n)
    deg = S.ones(1,n)
    assert deg*D == S.eye(n)[0,:]
    B = D[:,1:]
    W = S.diag(*(weight(p,j) for j in js))
    G = B.T*W*B
    row = dict(p=p, j=js, weights=list(W.diagonal()), cycle_rank=n-1,
               gram=G.tolist(), gram_det=int(G.det()))
    if p == 2:
        row['T2_status'] = 'bad-characteristic-excluded'
        return row
    T = S.Matrix([multiplicities(p,x,js) for x in js]).T
    assert deg*T == 3*deg
    assert W*T == T.T*W
    H = E*T*D
    A = H[1:,1:]
    drift = H[1:,0]
    assert H[0,:] == 3*S.eye(n)[0,:]
    assert T*B == B*A and G*A == A.T*G
    # Unique rational degree-one Eisenstein section when A-3I invertible.
    u = W.inv()*S.ones(n,1)
    u = u / (deg*u)[0]
    assert T*u == 3*u and (deg*u)[0] == 1
    assert B.T*W*u == S.zeros(n-1,1)
    assert (3*S.eye(n-1)-A).det() != 0
    den = lcm(*(int(v.q) for v in u))
    primitive = den*u
    assert reduce(gcd,(int(v) for v in primitive)) == 1
    assert H[1:,0] == (3*S.eye(n-1)-A)*(E*u)[1:,0]
    # Preserve exact integral obstruction rather than silently divide mod 3.
    char = [int(v) for v in A.charpoly().all_coeffs()]
    row.update(T2=T.tolist(), action=A.tolist(), drift=list(drift),
               section=[str(v) for v in u], section_denominator=den,
               charpoly=char, det=int(A.det()))
    return row


def reverse_smith(D, U, V, y):
    """Return integer particular solution and entire kernel, or exact refusal."""
    z = U*y
    v = S.zeros(D.cols,1)
    free = []
    for i,d in enumerate(D.diagonal()):
        if d == 0:
            if z[i] != 0: return None, ('zero-row',i,int(z[i]))
            free.append(V[:,i])
        elif z[i] % d:
            return None, ('divisibility',i,int(z[i]),int(d))
        else:
            v[i] = z[i]//d
    return V*v, free


def smith_receipt(A):
    D,U,V = smith_normal_decomp(A,domain=S.ZZ)
    assert U*A*V == D and abs(U.det()) == abs(V.det()) == 1
    assert D == S.diag(*D.diagonal())
    ds = [abs(int(v)) for v in D.diagonal()]
    assert ds == [1]*22+[2,2,2,18,0]
    checks = 0
    for j in range(A.cols):
        for sign in (-1,1):
            x = sign*S.eye(A.cols)[:,j]
            y = A*x
            x0,K = reverse_smith(D,U,V,y)
            assert A*x0 == y and all(A*k == S.zeros(A.rows,1) for k in K)
            assert (V.inv()*(x-x0))[:-1,0] == S.zeros(A.cols-1,1)
            checks += 1
    refuses = []
    for i,d in enumerate(ds):
        if d != 1:
            y = U.inv()[:,i]
            x,why = reverse_smith(D,U,V,y)
            assert x is None and why[1] == i
            refuses.append(why)
    return dict(diagonal=ds, left=U.tolist(), right=V.tolist(),
                roundtrip_checks=checks, refusal_witnesses=refuses)


def main():
    atlas = []
    coords = []
    cycles = []
    for p in OGG:
        ss = supersingular(p)
        assert all(b == 0 for a,b in ss)
        js = sorted(a for a,b in ss)
        coords.extend((p,j) for j in js)
        cycles.extend((p,j) for j in js[1:])
        atlas.append(build(p,js))
    for carrier in (coords,cycles):
        rank = {v:i for i,v in enumerate(carrier)}
        assert len(rank) == len(carrier)
        for i,v in enumerate(carrier): assert rank[v] == i and carrier[rank[v]] == v
    assert len(coords) == 42 and len(cycles) == 27
    blocks = [S.Matrix(r['action']) for r in atlas if r['cycle_rank']]
    A = S.diag(*blocks)
    assert A.shape == (27,27)
    det = int(A.det())
    # Singular modulo 3 forbids conjugacy to any invertible ternary linear operator.
    singular = [r['p'] for r in atlas if r.get('det',1)%3 == 0]
    assert bool(singular) == (det%3 == 0)
    rank3 = DomainMatrix.from_Matrix(A).convert_to(S.GF(3)).rank()
    assert A.rank() == 26 and rank3 == 25
    smith = smith_receipt(A)
    # Existing phase-preserving inner-inversion quotient has 3 singleton
    # and 12 double fibres; its prime rechart is bijective on 15 labels.
    actual_fibres = sorted(r['cycle_rank'] for r in atlas)
    phase_fibres = [1]*3+[2]*12
    assert actual_fibres != phase_fibres and actual_fibres.count(0) == 5
    print(json.dumps(dict(strata=atlas, coordinates=coords, cycles=cycles,
                          T2_cycle_det=det, singular_mod3_strata=singular,
                          rank_Q=26, rank_F3=rank3, smith=smith,
                          cycle_fibre_sizes=actual_fibres, phase_fibre_sizes=phase_fibres),
                     default=int,indent=2))
    print('PASS: 42 coordinate and 27 cycle roundtrips; weighted Hecke and residual laws')
    print('T2 residual determinant:',det,'singular modulo 3:',singular)
    print('Smith:',smith['diagonal'],'reverse checks:',smith['roundtrip_checks'],'refusals:',len(smith['refusal_witnesses']))
    print('rational section denominators:',[(r['p'],r.get('section_denominator')) for r in atlas])


if __name__ == '__main__': main()
