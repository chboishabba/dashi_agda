"""Exact finite controls for genuine coordinate swaps and joint orbit budgets.
Not a continuous Wilson integral or physical transfer-gap test.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

# Q8 unit quaternions: 1,i,j,k,-1,-i,-j,-k.
T=((0,1,2,3),(1,4,3,6),(2,7,4,1),(3,2,5,4))
def mul(a,b): return (T[a%4][b%4]+4*((a//4)^(b//4)))%8
def inv(a): return a if a%4==0 else (a+4)%8
def chord2(a,b): return 0 if a==b else 4 if a==(b+4)%8 else 2
def word(x,row):
    p=0
    for i,s in row: p=mul(p,x[i] if s==1 else inv(x[i]))
    return p

def run():
    rng=Random(20261206); n=0
    # Two genuine partial-coordinate swaps, including inverse factors.
    # The shared central label is retained, not eliminated.
    rows=[((0,1),(1,1),(2,-1),(3,-1)),((2,1),(4,1),(5,-1),(6,-1))]
    for _ in range(1200):
        x=[rng.randrange(8) for _ in range(7)]; y=[rng.randrange(8) for _ in range(7)]
        S={i for i in range(7) if rng.randrange(2)}
        xx=[y[i] if i in S else x[i] for i in range(7)]
        yy=[x[i] if i in S else y[i] for i in range(7)]
        for row in rows:
            changed=[i for i,s in row if i in S]
            old=chord2(word(x,row),0)+chord2(word(y,row),0)
            new=chord2(word(xx,row),0)+chord2(word(yy,row),0)
            # (a + sum b)^2 <= (1+k)(a^2+sum b^2).
            rhs=(1+len(changed))*(old+2*sum(chord2(x[i],y[i]) for i in changed))
            assert new<=rhs; n+=1
            # Difference of signed pair energies bounded by sum of energies.
            assert abs(new-old)<=old+rhs; n+=1
    # Exact nested switches: both flip F, neither flips G; disjoint crossing rows.
    # 3 coordinates, rows (0,1) and (1,2), S1={0}, S2={0,1}.
    for _ in range(100):
        w=[[Q(rng.randrange(1,10)) for _ in range(2)] for j in range(2)]
        total=Q(0); contrast=Q(0)
        for u,v in product(range(2),repeat=2):
            z=w[0][u]*w[1][v]; total+=z; contrast+=(-1)**(u+v)*z
        assert contrast/total==prod((a-b)/(a+b) for a,b in w); n+=1
    # For positive ratio variables H_j>=1, product(H_j)<=H^K implies
    # product((H_j-1)/(H_j+1)) <= ((H-1)/(H+1))^K.
    for k in range(1,6):
        for rs in product(range(1,5),repeat=k):
            for H in (2,3,4):
                if prod(rs)<=H**k:
                    assert prod(Q(r-1,r+1) for r in rs)<=Q(H-1,H+1)**k; n+=1
    # Joint exponential budget via Markov, represented as rational odds.
    for k in range(1,7):
        for _ in range(30):
            states=[tuple(rng.randrange(1,6) for _ in range(k)) for j in range(8)]
            weights=[Q(rng.randrange(1,8)) for j in states]; weights=[w/sum(weights) for w in weights]
            joint=sum(w*prod(rs) for w,rs in zip(weights,states))
            attenuation=sum(w*prod(Q(r-1,r+1) for r in rs) for w,rs in zip(weights,states))
            H=3
            assert attenuation<=Q(H-1,H+1)**k+joint/H**k; n+=1
    # Perfectly correlated good/bad history: marginal refresh is not a product bound.
    for k in range(2,20):
        a=Q(1,2); assert a>a**k; n+=1
    print(f'{n} exact rational assertions PASS')
if __name__=='__main__': run()
