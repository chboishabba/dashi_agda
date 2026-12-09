"""Actual signed-Golay normalizer of the selected intrinsic Leech W.

Classical sextet / monomial Leech action; original code and rotation
owners reused. Count only signed coordinate permutations, not Co0.
"""
from itertools import permutations, product
from collections import defaultdict
from sympy import Matrix, eye
from scripts.check_x369_concrete_leech_golay_glue import (
    golay, GENERATORS, generator_columns, membership,
)
from scripts.check_pleccative_intrinsic_leech_ramification import BLOCKS,MATS,numerator,rotate

IDENTITY=tuple(range(6))
REVERSERS=(
 ((6,13,5,8,4,2,0,7,3,9,10,18,23,1,14,15,22,20,11,19,17,21,16,12),282193),
 ((0,1,3,2,4,11,7,6,18,9,13,5,21,10,14,15,19,20,8,16,17,12,22,23),17118),
 ((0,1,3,2,7,8,6,4,5,9,15,20,23,13,14,10,22,18,17,19,11,21,16,12),25521),
 ((0,2,1,3,9,8,6,7,5,4,18,11,15,13,14,12,16,23,10,22,21,20,19,17),282193),
 ((0,1,3,2,4,8,6,7,5,14,10,18,16,13,9,15,12,20,11,21,17,19,23,22),282193),
)

def permute_mask(x,p):
    return sum(((x>>i)&1)<<j for i,j in enumerate(p))

def signed_matrix(p,mask):
    return Matrix(24,24,lambda i,j:(-1 if mask>>i&1 else 1) if p[j]==i else 0)

def reduce_basis(gens):
    piv={}
    for g in gens:
        while g:
            i=g.bit_length()-1
            if i in piv:g^=piv[i]
            else:piv[i]=g;break
    def reduce(g):
        for i,b in sorted(piv.items(),reverse=True):
            if g>>i&1:g^=b
        return g
    return reduce

def local_options(epsilon,t):
    reduce=reduce_basis(GENERATORS)
    out=[]
    for k,b in enumerate(BLOCKS):
        dst=BLOCKS[t[k]];a=MATS[k];c=MATS[t[k]]
        choices=[]
        for p in permutations(range(4)):
            for s in range(16):
                if not all(a[i][j]*(-1 if ((s>>i)^(s>>j))&1 else 1)
                           == (c[p[i]][p[j]] if epsilon==1 else c[p[j]][p[i]])
                           for i in range(4) for j in range(4)):continue
                sig=tuple(reduce(sum(((g>>x)&1)<<dst[p[i]]
                          for i,x in enumerate(b))) for g in GENERATORS)
                sign=reduce(sum(((s>>i)&1)<<dst[p[i]] for i in range(4)))
                choices.append((p,s,sig+(sign,)))
        assert len(choices)==24
        out.append(choices)
    return out

def triples(a,b,c):
    for x,y,z in product(a,b,c):
        yield (x,y,z),tuple(u^v^w for u,v,w in zip(x[2],y[2],z[2]))

def count_lifts(epsilon,t):
    cs=local_options(epsilon,t)
    left=defaultdict(int)
    for _,s in triples(*cs[:3]):left[s]+=1
    return sum(left[s] for _,s in triples(*cs[3:]))

def certify():
    w=numerator()/2;code=golay()
    # Support components force every monomial normalizer to permute the
    # six tetrads. Local enumeration covers every signed permutation
    # on each tetrad; syndrome equality enforces all 12 Golay generators
    # and the sign word simultaneously.
    assert count_lifts(1,IDENTITY)==6144
    assert count_lifts(-1,IDENTITY)==0
    for k,(p,mask) in enumerate(REVERSERS):
        assert mask in code and {permute_mask(x,p) for x in code}==code
        s=signed_matrix(p,mask)
        assert s*s==eye(24) and s*w*s==w*w
        t=list(IDENTITY);t[k],t[k+1]=t[k+1],t[k]
        assert all({p[i] for i in b}==set(BLOCKS[t[j]])
                   for j,b in enumerate(BLOCKS))
        for x in generator_columns():
            assert membership(tuple(map(int,s*Matrix(x)))) is not None
    # Adjacent swaps generate S6; parity of tetrad permutation is the
    # conjugation sign, since the block-preserving anti coset is empty.
    # Every fibre is a coset of the 6144-element kernel.
    return dict(block_preserving_centralizer=6144,
        block_preserving_reversers=0,adjacent_reversing_involutions=5,
        monomial_normalizer_order=6144*720,monomial_centralizer_order=6144*360,
        complete_Co0_normalizer_claimed=False)

if __name__=='__main__':
    print(certify())
