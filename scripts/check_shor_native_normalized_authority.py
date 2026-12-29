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
    forward_receipts(C,s,u)
    masses=C.masses(u)
    assert C.fold(masses)==ONE
    _,cuts=C.cuts(masses,Q(1,4),(8,32,128,512))
    g=grid(cuts,64)
    return n*(target_count+1),sum(x is not None for x in g),sum(x is None for x in g)



def uniform_reciprocal_checks(table):
    """Replay cancellation of the actual predecessor product at inverse root."""
    roots=prior_factors=0
    for M,p in table.items():
        def times(a,b):return reduced(p,mul(a,b))
        def root(k):return reduced(p,ONE+[Q(0)]*(k%M))
        def star(a):
            out=[]
            for k,c in enumerate(reversed(a)):out=add(out,scale(root(-k),c))
            return out
        assert star(binomial(M))==[]
        P=ONE;U=ONE
        for d in range(1,M):
            w=difference_inverse(table,M,d)
            assert times(root(-d),root(d))==ONE
            # From w*(z^d-1)=1, the inverse of z^(-d)-1 is -(w+1).
            b=star(binomial(d));v=scale(add(w,ONE),-1)
            assert times(b,v)==ONE;roots+=1
            if M%d==0:
                q,r=divide(table[d],binomial(d));assert not r
                a=star(table[d]);u=times(star(q),v)
                assert times(a,u)==ONE
                P=times(P,a);U=times(U,u);prior_factors+=1
        assert times(P,U)==ONE
        assert times(P,star(p))==star(binomial(M))
        assert times(U,times(P,star(p)))==star(p)==[]
    return roots,prior_factors


def uniform_orientation_checks(C):
    n=C.n;phase=lambda i,j:C.root(4*i*j)
    count=0
    for i in range(n):
        for j in range(n):
            terms=[]
            for k in range(n):
                left=C.times(phase(i,n-k),phase(k,j))
                right=C.times(phase(i,k),phase(k,n-j))
                a=C.times(C.star(phase(k,i)),phase(k,j))
                b=C.times(C.star(phase(k,j)),phase(k,i))
                assert left==a and right==b
                assert a==phase(k,j-i) and b==phase(k,i-j)
                terms.append(a);count+=1
            assert C.fold(terms)==([Q(n)] if i==j else [])
    return count


def folded_receipt(C):
    n=C.n;M=4*n;H=[]
    for a in range(2*n):H=add(H,ONE+[Q(0)]*((a*a)%M))
    raw=mul(add(ONE,scale(ONE+[Q(0)]*n,-1)),H)
    u,f=divide(C.p,raw)
    v,alpha=divide(C.p,scale(f,Q(1,2*n)))
    q=add(u,scale(v,2*n))
    assert alpha==C.alpha
    assert raw==add(scale(alpha,2*n),mul(C.p,q))


def forward_receipts(C,t,u):
    for k,row in enumerate(u):
        for j,out in enumerate(row):
            raw=[]
            for x in range(C.n):
                term=mul(mul(C.alpha,ONE+[Q(0)]*(4*k*x)),t[x][j])
                raw=add(raw,term)
            q,r=divide(C.p,raw)
            assert r==out and raw==add(out,mul(C.p,q))


def scalar_receipts(C):
    a=C.alpha;raw=[]
    for k,c in enumerate(reversed(a)):
        raw=add(raw,[c]+[Q(0)]*((C.M-1)*k))
    q,r=divide(C.p,raw)
    assert r==C.star(a)==a and raw==add(r,mul(C.p,q))
    raw=mul(a,a);q,r=divide(C.p,raw)
    assert r==[Q(1,C.n)] and raw==add(r,mul(C.p,q))


def scalar_magnitude_checks(C):
    n=C.n;L=2*n;M=4*n
    H=C.fold(C.root(a*a) for a in range(L))
    raw=[]
    for a in range(L):raw=add(raw,ONE+[Q(0)]*((a*a)%M))
    assert C.reduce(raw)==H
    shifted=0
    for b in range(L):
        f=lambda a:C.times(C.star(C.root(b*b)),C.root(a*a))
        assert C.fold(f(a+b) for a in range(L))==C.fold(f(a) for a in range(L))
        for a in range(L):
            assert C.root((a+L)**2)==C.root(a*a)
            assert f(a+b)==C.times(C.root(a*a),C.root(2*a*b))
            shifted+=1
    corr=[]
    for a in range(L):
        s=C.fold(C.root(2*a*b) for b in range(L))
        assert s==([Q(L)] if a==0 else [])
        corr.append(C.times(C.root(a*a),s))
    assert C.fold(corr)==C.times(C.star(H),H)==[Q(L)]
    i=C.root(n);factor=add(ONE,scale(i,-1))
    assert C.times(i,i)==[Q(-1)]
    assert C.times(C.star(factor),factor)==[Q(2)]
    alpha=C.times(scale(factor,Q(1,L)),H)
    assert alpha==C.alpha
    assert C.times(C.star(alpha),alpha)==[Q(1,n)]
    # Magnitude alone cannot determine reality: quarter-turn alpha.
    rotated=C.times(i,alpha)
    assert C.times(C.star(rotated),rotated)==[Q(1,n)]
    assert C.star(rotated)!=rotated
    assert C.times(rotated,rotated)==[Q(-1,n)]
    return shifted,L


def degree_recurrence_checks(table):
    from math import gcd
    for m,p in table.items():
        d=len(p)-1
        prior=sum(len(q)-1 for k,q in table.items() if k<m and m%k==0)
        assert prior+d==m
        assert d==sum(gcd(k,m)==1 for k in range(1,m+1))>0
    return len(table)


def main():
    table,_=construct(32);checks=phase_checks(table)
    roots,prior=uniform_reciprocal_checks(table);orientations=0
    degrees=degree_recurrence_checks(table);shifted=strides=0
    matrices=adjoints=stars=entries=accepted=refused=0
    for n in range(1,9):
        C=Carrier(n,table);C.positive((8,32,128,512))
        m,a=matrix_checks(C);matrices+=m;adjoints+=a;stars+=conjugation_checks(C)
        orientations+=uniform_orientation_checks(C);folded_receipt(C)
        sh,st=scalar_magnitude_checks(C);shifted+=sh;strides+=st
        scalar_receipts(C)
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
    print("RECEIPTS",entries,"literal forward entries;",16,"scalar receipts",flush=True)
    print("SCALAR CONTROLS",degrees,"degree recurrences;",shifted,"shifted terms;",strides,"cyclic sums;",8,"magnitude and nonreal-phase controls",flush=True)
    print('UNIFORM ROUTE CONTROLS',roots,'reciprocal binomial units;',prior,'predecessor factor units;',len(table),'modulus cancellations;',orientations,'phase pair triples;',8,'folded conservation receipts',flush=True)
    print('PASS',checks,'difference inverse/order/sum triples;',matrices,'matrix products;',adjoints,'adjoint entries;',stars,'basis conjugation comparisons;',entries,'literal amplitude entries;',accepted,'admitted;',refused,'refused',flush=True)
if __name__=='__main__':main()
