"""Exact finite controls for P.408 family switches; not a continuum proof."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import sympy as s

rng = Random(408)
# Complete Euclidean Gram identity, independent of dimension.
norm = lambda v: sum(x*x for x in v)
for n in range(2, 7):
    v = [s.symbols(f'x{i}_0:4') for i in range(n)]
    total = [sum(row[k] for row in v) for k in range(4)]
    rhs = sum(norm([v[i][k]-v[j][k] for k in range(4)]) for i in range(n) for j in range(i+1,n))
    assert s.expand(n*sum(map(norm,v))-norm(total)-rhs)==0

# Actual two-copy orbit algebra on the +/-1 center subgroup, with
# interacting columns inside each of three nonincident blocks. The two
# exteriors may differ outside the common time patch. Weight = 2**score.
T, M, W = 8, 3, 2
intervals = ({2,3}, {1,2,3,4})
I, J = 2, 6

def mark(h,t):
    return h[0][t][0]*h[1][t][1]+h[1][t][0]*h[2][t][1]+h[0][t][1]

def weight(h,ext):
    score = 0
    for b in range(M):
        for t in range(T):
            row, nxt = h[b][t], h[b][(t+1)%T]
            score += row[0]*row[1] + sum(row[j]*ext[b][t][j]+row[j]*nxt[j] for j in range(W))
    return Q(2)**score

def switch(u,v,b,mask):
    a,c = [[list(row) for row in block] for block in u], [[list(row) for row in block] for block in v]
    for k,region in enumerate(intervals):
        if mask>>k&1:
            for t in region: a[b][t],c[b][t]=c[b][t],a[b][t]
    return a,c

def delta(u,v,b):
    return mark(u[:b+1]+v[b+1:],I)-mark(u[:b]+v[b:],I)

checks=0
for _ in range(192):
    draw=lambda: [[[rng.choice((-1,1)) for _ in range(W)] for _ in range(T)] for _ in range(M)]
    u,v,e,f=draw(),draw(),draw(),draw()
    for b in range(M):
        for t in range(1,5): f[b][t]=e[b][t][:]
    assert sum(delta(u,v,b) for b in range(M))==mark(u,I)-mark(v,I)
    for b in range(M):
        vals=[]; terms=[]
        for mask in range(4):
            a,c=switch(u,v,b,mask)
            w=weight(a,e)*weight(c,f)
            val=delta(a,c,b)*(mark(a,J)-mark(c,J))/Q(2)
            assert val==(-1)**mask.bit_count()*delta(u,v,b)*(mark(u,J)-mark(v,J))/Q(2)
            vals.append(w); terms.append(w*val)
        assert vals[0]*vals[3]==vals[1]*vals[2]
        assert sum(terms)/sum(vals)==delta(u,v,b)*(mark(u,J)-mark(v,J))/Q(2)*(vals[0]-vals[1])/(vals[0]+vals[1])*(vals[0]-vals[2])/(vals[0]+vals[2])
        checks+=1

# Positive finite hidden exterior: both local conditional means are
# supported at their own time, conditional covariance is zero, but the
# retained exterior transports correlation arbitrarily far (r -> 1).
for r in (Q(0),Q(1,2),Q(99,100)):
    for n in range(1,9):
        # Q0,Qn have uniform marginals and correlation r**n;
        # observed spins have conditional mean 1/2 times their exterior.
        law=[(q,z,x,y,(1+r**n*q*z)/4*(1+Q(1,2)*q*x)/2*(1+Q(1,2)*z*y)/2) for q,z,x,y in product((-1,1),repeat=4)]
        assert sum(w for q,z,x,y,w in law)==1
        assert sum(x*y*w for q,z,x,y,w in law)==r**n/4
print(f'5 symbolic Gram identities; {checks} exact block-switch orbits; 24 retained-exterior controls PASS')
