"""Authenticated additive coefficient partition of the original reduced delay tangent.

One global contribution plus one contribution per mediator cell, including
all directed faces launched from that cell. Polynomial centres sum exactly;
absolute row errors add, never cancel. No physical/stability PASS here.
"""
import sympy as S
from solar_steelman_history_matrix_enclosure import construct

def source(a,l):
    parent=a['parent'][l];f=a['flows'][l]
    if f==0:raise ValueError('zero face flow kink')
    return parent if f>0 else l

def piece(m,a,lo,hi,degree=8,cell=-1):
    n=len(a['models']);assert cell==-1 or 0<=cell<n
    ids=[] if cell==-1 else [cell]
    faces=[l for l in a['order'][1:] if source(a,l)==cell]
    return construct(m,a,lo,hi,degree=degree,
                     material_cells=ids,edge_cells=faces,
                     include_global=cell==-1)

def assemble(parts,n):
    """Map keyed by -1,0,...,n-1; refuse incomplete or extra coverage."""
    expected=set(range(-1,n))
    if set(parts)!=expected:raise ValueError('incomplete or duplicate cell coverage')
    first=parts[-1]
    if len(first)!=4:raise ValueError('expected four matrix operators')
    matrices=[S.MutableSparseMatrix(P.rows,P.cols,{}) for P,e in first]
    errors=[S.Integer(0)]*4
    for k in sorted(parts):
        z=parts[k]
        if len(z)!=4:raise ValueError('missing operator from cell')
        for j,(P,e) in enumerate(z):
            if P.shape!=matrices[j].shape or e<0:raise ValueError('incompatible coefficient piece')
            if any(v.has(S.Float) for v in P.values()):raise TypeError('non-exact polynomial')
            matrices[j]+=P
            errors[j]+=e
    return tuple(zip(matrices,errors))

def fixture():
    A=S.MutableSparseMatrix(2,2,{(0,0):S.Integer(1)})
    Z=S.MutableSparseMatrix(2,2,{(0,0):S.Integer(-1)})
    def packet(P,e):return tuple((P,e) for _ in range(4))
    out=assemble({-1:packet(A,S.Rational(1,10)),0:packet(Z,S.Rational(1,100))},1)
    assert all(P==S.zeros(2) and e==S.Rational(11,100) for P,e in out)
    for bad in ({0:packet(Z,0)},{-1:packet(A,0),0:packet(Z,0),1:packet(Z,0)}):
        try:assemble(bad,1)
        except ValueError:pass
        else:raise AssertionError('coverage gap accepted')
    print('PASS exact additive four-operator partition with noncancelling errors and coverage rejection')
if __name__=='__main__':fixture()
