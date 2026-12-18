#!/usr/bin/env python3
"""Exact CM primitive saturation, not native moduli recognition.
Literal class-number-three polynomial inputs: NumberDB T129
https://numberdb.org/Hilbert_class_polynomials (Sage/FLINT and PARI cross-check).
Original 42 marks and atlas: check_paper9_monster_cm_incidence.py.
"""
import json
from math import gcd
from functools import reduce
from sympy import Matrix, ZZ, factorint
from sympy.matrices.normalforms import smith_normal_decomp
from check_paper9_monster_cm_incidence import POLY, ATLAS, factor_linear

EXTRA = {
    -23: (1, 3491750, -5151296875, 12771880859375),
    -31: (1, 39491307, -58682638134, 1566028350940383),
    -59: (1, 30197678080, -140811576541184, 374643194001883136),
    -83: (1, 2691907584000, -41490055168000000, 549755813888000000000),
    -211: (1, 65873587288630099968, 277390576406111100862464, 5310823021408898698117644288),
    -283: (1, 89611323386832801792000, 90839236535446929408000000, 201371843156955365376000000000),
}

def column(poly):
    out=[]
    for p,js in ATLAS.items():
        roots,_=factor_linear(poly,p)
        out.extend(roots.get(j,0) for j in js)
    return out

def pivots_mod(A,p):
    a=[[int(v)%p for v in row] for row in A.tolist()]
    r=0; pivots=[]
    for j in range(A.cols):
        k=next((k for k in range(r,A.rows) if a[k][j]),None)
        if k is None: continue
        a[k],a[r]=a[r],a[k]
        inv=pow(a[r][j],-1,p)
        a[r]=[v*inv%p for v in a[r]]
        for k in range(A.rows):
            if k!=r:
                v=a[k][j]
                a[k]=[(x-v*y)%p for x,y in zip(a[k],a[r])]
        pivots.append(j); r+=1
        if r==A.rows: break
    return pivots

def main():
    marks=sorted(POLY)+list(EXTRA)
    A=Matrix([column((POLY|EXTRA)[d]) for d in marks]).T
    C=A[:,:42]; det=int(C.det()); primes=sorted(factorint(abs(det)))
    assert A.shape==(42,48)
    assert len(pivots_mod(C,2))==36
    # Each extra column can increase mod-2 rank by at most one.
    # Thus six additions are necessary, and this family attains it.
    minors=[]; g=abs(det)
    for p in primes:
        ix=pivots_mod(A,p); assert len(ix)==42
        d=int(A[:,ix].det()); assert d%p
        g=gcd(g,d); minors.append(dict(prime=int(p),columns=ix,determinant=d,gcd=g))
    assert g==1
    D,U,V=smith_normal_decomp(A,domain=ZZ)
    assert U*A*V==D and abs(U.det())==abs(V.det())==1
    assert all(abs(D[i,i])==1 for i in range(42))
    assert all(D[i,j]==0 for i in range(42) for j in range(48) if i!=j)
    R=V[:,:42]*Matrix.diag(*(D[i,i] for i in range(42)))*U
    K=V[:,42:]
    assert A*R==Matrix.eye(42) and A*K==Matrix.zeros(42,6)
    # All preimages are R*y + K*z, z integral, not unique source marks.
    for i in range(42):
        for sign in (-1,1):
            y=sign*Matrix.eye(42)[:,i]; assert A*(R*y)==y
    assert abs((R.row_join(K)).det())==1
    print(json.dumps(dict(marks=marks,base_det=det,minor_certificates=minors,
          right_inverse=R.tolist(),kernel=K.tolist(),smith=[1]*42,
          signed_target_checks=84,minimum_extra_columns=6),default=int))
    print("PASS: primitive integral surjection; six free marked-source directions")

if __name__=="__main__": main()
