"""Direct FM bar producer -> existing primitive Smith receiver.
Finite chart constants are inputs, not inferred from a Hodge projection.
The full marked comparison is expensive: count before allocating matrices.
"""
from itertools import product
from math import comb, prod
from sympy import Matrix, zeros
from check_monic_fm_bar import Overlap, add
from check_primitive_precision_receiver import acquire


def rank_dr(A,q,fil=0):
    if q<0 or q>A.n or q>=A.J:return 0
    hi=A.J-1-q;lo=max(0,fil-q)
    if lo>hi:return 0
    # Number of PD exponent tuples of total degree in [lo,hi].
    count=comb(A.n+hi,A.n)-(comb(A.n+lo-1,A.n) if lo else 0)
    return comb(A.n,q)*prod(A.m)*count


def rank_total(O,g,d):
    return sum(rank_dr(O.chart(g,n),d+n-side,O.w if not side else 0)
               for n in range(3) for side in (0,1))


def basis(O,g,d):
    for n in range(3):
        A=O.chart(g,n)
        for side in (0,1):
            q=d+n-side
            if 0<=q<=A.n:
                for key in A.basis(q,O.w if not side else 0):yield n,side,key


def columns(O,G,h):
    """Column generators of original mod-h and mod-M equations; shared source x.
    Store only the current sparse column. This is the same receiver as before,
    multiplying the first congruence by c=M/h so both live at modulus M.
    """
    M=5**O.N
    if M%h:raise ValueError('h must divide M')
    c=M//h
    for n,s,key in basis(O,G,1):
        R={(0,k):c*v%M for k,v in O.total_column(G,n,s,key).items() if c*v%M}
        f=O.precision(G,h,n)
        R.update({(1,(n,s,k)):c*v%M for k,v in f.apply({key:1}).items() if c*v%M})
        yield ('x',(n,s,key)),R
    for n,s,key in basis(O,h,0):
        R={(1,k):v%M for k,v in O.total_column(h,n,s,key).items() if v%M}
        yield ('u',(n,s,key)),R


def solve(O,G,h,mark,*,max_cells=1_000_000):
    """Small complete presentations only. Refusal is UNKNOWN, not nonmembership.
    Caller must independently certify mark normalization and real constants.
    The same exact chart data are used in every block.
    """
    dims=[rank_total(O,G,2),rank_total(O,G,1),rank_total(O,h,1),rank_total(O,h,0)]
    a,b,c,d=dims
    if (a+c)*(b+d+a+c)>max_cells:
        return {'status':'UNKNOWN_RESOURCE','ranks':dims,'dense_cells_upper':(a+c)*(b+d+a+c)}
    r0=list(basis(O,G,2));s0=list(basis(O,G,1));r1=list(basis(O,h,1));s1=list(basis(O,h,0))
    assert [len(x) for x in (r0,s0,r1,s1)]==dims
    def mat(rows,cols,f):
        lookup={x:i for i,x in enumerate(rows)};A=zeros(len(rows),len(cols))
        for j,k in enumerate(cols):
            for t,v in f(k).items():A[lookup[t],j]=v
        return A
    D=mat(r0,s0,lambda k:O.total_column(G,*k))
    T=mat(r1,s1,lambda k:O.total_column(h,*k))
    def restrict(key):
        n,s,k=key;return {(n,s,l):v for l,v in O.precision(G,h,n).apply({k:1}).items()}
    R=mat(r1,s0,restrict)
    unknown=set(mark)-set(r1)
    if unknown:raise ValueError('mark outside actual degree-one basis')
    target=Matrix([mark.get(k,0) for k in r1])
    out=acquire(D,R,T,target,h,5**O.N//h)
    return {'status':'MEMBER' if out['member'] else 'NONMEMBER','ranks':dims,'certificate':out}


def check():
    # Full production chart shape at M=125, low-contact h=5, G=25.
    # The input constants here are explicit diagnostic units, not actual AP199 values.
    O=Overlap((125,125,125),({(0,0,0):5},{(0,0,0):1},{(0,0,0):1}),0,1,1,3)
    out=solve(O,25,5,{})
    assert out['status']=='UNKNOWN_RESOURCE'
    print('Full chart ranks (source d2,d1,target d1,d0):',out['ranks'])
    print('Dense receiver upper cells:',out['dense_cells_upper'])
    # Check exact enumeration and first real columns without materialising the full chart.
    # A deliberately tiny monic chart, weight two, tests the dimension formula.
    P=Overlap((1,1),({(0,0):5},{(0,0):1}),0,1,1,1)
    nchecks=0
    for n,d in product(range(3),range(4)):
        A=P.chart(1,n)
        for fil in (0,2):
            assert rank_dr(A,d,fil)==sum(1 for _ in A.basis(d,fil));nchecks+=1
    for d in range(3):assert rank_total(P,1,d)==sum(1 for _ in basis(P,1,d));nchecks+=1
    it=columns(O,25,5)
    for _ in range(24):
        (_,key),R=next(it)
        assert all(0<=x<125 for x in R.values())
        assert all(side in (0,1) for side,_ in R);nchecks+=1
    print('PASS',nchecks,'rank/stream controls; full chart refused before allocation')

if __name__=='__main__':check()
