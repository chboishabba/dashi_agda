"""Literal same-carrier difference inverses, finite Fourier admission and Born weights.
Public small finite fixtures; not a native kernel or resource acceptance.
"""
from fractions import Fraction as Q
from random import Random
from check_shor_native_all_order_family import construct,common,geometric,product,binomial,bezout,ONE
from check_shor_native_general_cyclotomic import add,mul,scale,divide
from check_whole_normalization import Carrier,grid,Refusal


def reduced(p,a):
    q,r=divide(p,a)
    return r


def difference_inverse(table,M,k):
    # P_g = P_k*u + P_M*v, P_M = Phi_M*P, G = Phi_M*R.
    # P_g*(-H/b) + Phi_M*(R/b) = 1, hence the literal inverse.
    p=table[M];g,a,b,u,v=common(k,M)
    assert g*a==k and g*b==M and g<=k<M
    G,H=geometric(g,b)
    ds=[j for j in range(1,M) if M%j==0]
    P=product([table[j] for j in ds]);R=product([table[j] for j in ds if g%j])
    assert mul(p,P)==binomial(M) and mul(p,R)==G
    l=scale(H,-Q(1,b));r=scale(R,Q(1,b))
    w=mul(u,l);z=add(mul(mul(P,v),l),r)
    assert bezout(binomial(k),p,w,z)==ONE
    return reduced(p,w)


def phase_checks(table):
    checks=0
    for M in range(1,33):
        p=table[M]
        assert len(p)>1
        assert reduced(p,binomial(M))==[]
        for k in range(1,M):
            w=difference_inverse(table,M,k)
            assert reduced(p,mul(w,binomial(k)))==ONE
            assert reduced(p,[Q(1)]+[Q(0)]*k)!=ONE
            G,_=geometric(k,M)
            assert reduced(p,G)==[]
            checks+=1
    return checks


def matrix_checks(C):
    n=C.n
    F=[[C.times(C.alpha,C.root(4*i*j)) for j in range(n)] for i in range(n)]
    I=[[C.times(C.alpha,C.root(-4*i*j)) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            assert C.star(F[j][i])==I[i][j]
            for A,B in ((F,I),(I,F)):
                assert C.fold(C.times(A[i][k],B[k][j]) for k in range(n))==(ONE if i==j else [])
    return 2*n*n,n*n


def conjugation_checks(C):
    # Check basis images and all basis products, not a universal proof.
    basis=[C.root(j) for j in range(len(C.p)-1)]
    assert C.star([])==[] and C.star(ONE)==ONE
    assert C.star(C.alpha)==C.alpha and C.times(C.alpha,C.alpha)==[Q(1,C.n)]
    assert C.star(C.p)==[]
    checks=0
    for a in basis:
        assert C.star(C.star(a))==a
        for b in basis:
            assert C.star(C.times(a,b))==C.times(C.star(a),C.star(b))
            assert C.star(add(a,b))==add(C.star(a),C.star(b))
            checks+=2
    rng=Random(2026+C.n)
    for _ in range(12):
        a=C.reduce([Q(rng.randrange(-4,5),3) for _ in range(2*len(C.p))])
        b=C.reduce([Q(rng.randrange(-4,5),5) for _ in range(len(C.p))])
        q=[Q(rng.randrange(-3,4),7) for _ in range(3)]
        assert C.star(add(a,mul(C.p,q)))==C.star(a)
        assert C.star(C.times(a,b))==C.times(C.star(a),C.star(b))
        assert C.star(add(a,b))==add(C.star(a),C.star(b))
        assert C.star(C.star(a))==a
        checks+=4
    return checks


def original_table_controls(C,target_count,slots):
    # Original finite-vector semantics: uniform clean column, row-local
    # transposition to a supplied finite target, normalized Fourier.
    # The target table is a public fixture, not a circuit/compiler receipt.
    n=C.n
    t=[[C.alpha]+[[] for _ in range(target_count)] for _ in range(n)]
    s=[row[:] for row in t]
    for row,slot in zip(s,slots):row[0],row[slot]=row[slot],row[0]
    assert C.masses(t)==C.masses(s)==[[Q(1,n)] for _ in range(n)]
    u=C.transform(s,1)
    assert C.transform(u,-1)==s and C.gram(s)==C.gram(u)
    # Independent literal group-by-target coefficient formula; uses
    # alpha^2=1/n, not the same two normalization multiplications.
    direct=[[scale(C.fold(C.root(4*k*x) for x in range(n) if slots[x]==j),Q(1,n)) for j in range(target_count+1)] for k in range(n)]
    assert u==direct
    masses=C.masses(u)
    assert C.fold(masses)==ONE
    _,cuts=C.cuts(masses,Q(1,4),(8,32,128,512))
    g=grid(cuts,64)
    return n*(target_count+1),sum(x is not None for x in g),sum(x is None for x in g)


def main():
    table,_=construct(32);checks=phase_checks(table)
    matrices=adjoints=stars=entries=accepted=refused=0
    for n in range(1,9):
        C=Carrier(n,table);C.positive((8,32,128,512))
        m,a=matrix_checks(C);matrices+=m;adjoints+=a;stars+=conjugation_checks(C)
        for slots in ([1]*n,[1+(x%3) for x in range(n)]):
            e,y,z=original_table_controls(C,3,slots);entries+=e;accepted+=y;refused+=z
        # Inversion and adjoint do not identify the positive branch.
        # Both signs give identical normalized matrix products.
        C.alpha=scale(C.alpha,-1);C.positive_level=None
        matrix_checks(C)
        try:C.positive((8,))
        except Refusal:pass
        else:raise AssertionError('negative normalization accepted')
        print('dimension',n,'PASS, negative branch refused',flush=True)
    assert accepted+refused==1024
    print('PASS',checks,'difference inverse/order/sum triples;',matrices,'matrix products;',adjoints,'adjoint entries;',stars,'basis conjugation comparisons;',entries,'literal amplitude entries;',accepted,'admitted;',refused,'refused',flush=True)
if __name__=='__main__':main()
