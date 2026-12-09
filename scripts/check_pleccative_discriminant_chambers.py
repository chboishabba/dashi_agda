"""Six actual E8 glue chambers as alternating graphs in I*/I.
Use the original discriminant dual frame and exact ambient coordinate
split, not another abstract 12-bit space. Run locally, no CI required.
"""
from scripts.check_pleccative_mixed_glue_cube import P,Q
from scripts.check_x369_leech_discriminant_central_weld import (
    discriminant, discriminant_split, span, solve, apply, split_q,
)
from scripts.check_x369_three_e8_leech_common_glue import vector
from sympy import Matrix

MASK=(1<<12)-1

def perm(p):
    return Matrix(24,24,lambda i,j:int(i==p[j]))

def columns_of(actor,reps):
    return tuple(discriminant_split(vector(actor*reps[:,j]))[1]
                 for j in range(24))

def graph(columns):
    u=tuple(x&MASK for x in columns[:12])
    v=tuple(x>>12 for x in columns[:12])
    assert all((x&MASK)==0 for x in columns[12:])
    assert len(span(u))==12
    inv=span(u)
    l=tuple(apply(v,solve(inv,1<<i)) for i in range(12))
    for i in range(12):
        assert (l[i]>>i)&1==0
        for j in range(12):
            assert (l[i]>>j)&1==(l[j]>>i)&1
    return l

def certify():
    _,_,reps,_,_,_=discriminant()
    p,q=perm(P),perm(Q)
    actors=[p**i*q**j for j in range(2) for i in range(3)]
    columns=[columns_of(g,reps) for g in actors]
    graphs=[graph(c) for c in columns]
    assert graphs[0]==(0,)*12
    # All graph labels are isotropic; exactly 4096 labels in each.
    for l in graphs:
        assert all(split_q(u|(apply(l,u)<<12))==0 for u in range(4096))
    ranks=[[len(span([a^b for a,b in zip(l,m)])) for m in graphs] for l in graphs]
    assert ranks==[[0 if i==j else 8 if i//3==j//3 else 10
                   for j in range(6)] for i in range(6)]
    # Preserve the actual graph transport and cocycle through composition.
    checks=0
    for i,g in enumerate(actors):
        for j,h in enumerate(actors):
            k=next(k for k,a in enumerate(actors) if a==h*g)
            for v in range(24):
                assert apply(columns[j],columns[i][v])==columns[k][v]
                checks+=1
            for u in range(12):
                x=(1<<u)|(graphs[i][u]<<12)
                y=apply(columns[j],x)
                assert y>>12==apply(graphs[k],y&MASK)
                checks+=1
    return dict(graphs=graphs,rank_differences=ranks,
                intersections=[[2**(12-r) for r in row] for row in ranks],
                composition_basis_checks=checks,kernel_checked=False)

if __name__=='__main__':
    print(certify())
