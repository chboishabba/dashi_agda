"""Intrinsic fixed-point-free Eisenstein rotation of the ORIGINAL Leech.

Classical Golay sextets, quaternionic rotations, Eisenstein lattices and
Wilson odd-local Monster context credited to original sources.
The selected matrix was found against the literal source generators.
Run locally; no CI or Monster source-word identification asserted.
"""
from collections import Counter
from sympy import Matrix, eye
from scripts.check_x369_concrete_leech_golay_glue import (
    golay, generator_columns, membership, minimum_vectors, basis,
)
from scripts.check_pleccative_mixed_glue_cube import P,Q,signature,in_common

BLOCKS=((0,1,2,3),(5,6,8,13),(7,10,11,18),
        (4,15,17,20),(9,12,21,23),(14,16,19,22))
A=((-1,-1,-1,-1),(1,-1,-1,1),(1,1,-1,-1),(1,-1,1,-1))
B=((-1,1,1,-1),(-1,-1,-1,-1),(-1,1,-1,1),(1,1,-1,-1))
C=((-1,-1,-1,-1),(1,-1,1,-1),(1,-1,-1,1),(1,1,-1,-1))
MATS=(A,B,A,A,A,C)

def numerator():
    m=Matrix.zeros(24)
    for b,a in zip(BLOCKS,MATS):
        for i,x in enumerate(b):
            for j,y in enumerate(b):
                m[x,y]=a[i][j]
    return m

def rotate(x):
    y=[0]*24
    for b,a in zip(BLOCKS,MATS):
        for i,j in enumerate(b):
            s=sum(a[i][k]*x[b[k]] for k in range(4))
            assert s%2==0
            y[j]=s//2
    return tuple(y)

def label(x):
    return tuple((a-b)%3 for a,b in zip(x,rotate(x)))

def modrank(m,p=3):
    a=[[int(v)%p for v in row] for row in m.tolist()]
    r=0
    for j in range(len(a[0])):
        i=next((i for i in range(r,len(a)) if a[i][j]),None)
        if i is None:continue
        a[r],a[i]=a[i],a[r]
        a[r]=[v*pow(a[r][j],-1,p)%p for v in a[r]]
        for i in range(len(a)):
            if i!=r:
                k=a[i][j]
                a[i]=[(v-k*w)%p for v,w in zip(a[i],a[r])]
        r+=1
    return r

def certify(shell=False):
    code=golay()
    assert sorted(i for b in BLOCKS for i in b)==list(range(24))
    masks=[sum(1<<i for i in b) for b in BLOCKS]
    assert all(a|b in code for i,a in enumerate(masks) for b in masks[i+1:])
    m=numerator(); w=m/2; d=eye(24)-w; k=w-w*w
    assert m.T*m==4*eye(24) and m*m+2*m+4*eye(24)==Matrix.zeros(24)
    assert w**3==eye(24) and d*d==-3*w and k*k==-3*eye(24)
    assert d.det()==3**12 and w.trace()==-12
    for x in generator_columns():
        y=rotate(x);z=rotate(y)
        assert membership(y) is not None and membership(z) is not None
        assert rotate(z)==x
    b=Matrix(basis()); wb=b.inv()*w*b; db=eye(24)-wb
    assert all(t.q==1 for t in wb)
    gram=b.T*b/8
    form=(wb-wb**2).T*gram
    assert form.T==-form and modrank(form)==12 and modrank(db)==12
    assert all(int(t)%3==0 for t in form*db)
    # Original coordinate C6 is NOT this intrinsic Eisenstein actor.
    for p in (P,Q):
        a=Matrix(24,24,lambda i,j:int(i==p[j]))
        assert a*w!=w*a
    # Direct witness that the original common glue is not preserved.
    witness=None
    from scripts.check_pleccative_mixed_glue_cube import representatives, sub, scale
    reps,bs=representatives()
    ker=[scale(g,2) for g in bs]
    ker += [sub(g,reps[signature(g)]) for g in generator_columns()]
    for x in ker:
        assert in_common(x)
        if not in_common(rotate(x)) and witness is None:witness=x
    assert witness is not None
    out=dict(generator_checks=len(generator_columns()), intrinsic_order=3,
        real_fixed_rank=0, ramified_index=3**12, odd_local_rank=12,
        alternating_rank=12, common_glue_preserved=False,
        common_glue_counterexample=witness, coordinate_C6_commutes=False)
    if shell:
        counts=Counter(); families=Counter()
        for family,x in minimum_vectors():
            y=rotate(x);z=rotate(y);r=label(x)
            assert membership(y) is not None and sum(v*v for v in y)==32
            assert r==label(y)==label(z) and any(r)
            counts[r]+=1;families[family]+=1
        assert sum(counts.values())==196560 and len(counts)==65520
        assert set(counts.values())=={3}
        out.update(minimum_shell_counts=dict(families),occupied_residues=len(counts),
                   minimum_vectors_per_occupied_residue=3,
                   unoccupied_nonzero_residues=3**12-1-len(counts))
    return out

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--shell',action='store_true')
    print(certify(p.parse_args().shell))
