#!/usr/bin/env python3
"""P.23 exact conditional-pair overlap, not a continuous Wilson or Clay proof."""
from fractions import Fraction as F
from itertools import product
from math import isqrt

checks = 0


def check(ok):
    global checks
    assert ok
    checks += 1


def sqroot(x):
    n, d = isqrt(x.numerator), isqrt(x.denominator)
    assert n*n == x.numerator and d*d == x.denominator
    return F(n, d)


def sqnorm(x):
    return x[0]*x[0] + x[1]*x[1]


def sub(x, y):
    return (x[0]-y[0], x[1]-y[1])


def avg(vals, weights):
    return tuple(sum(w*v[k] for w, v in zip(weights, vals)) for k in (0,1))


# Exact two-ended law of a reversible positive 4-state group-walk transfer.
# All transition weights are squares with one denominator, so two-endpoint
# conditional affinity and the pair-swap Radon-Nikodym square root are rational.
S = range(4)
Z = list(product(S, repeat=2))
for weights in ((64,4,9,1), (100,1,4,1), (16,4,1,1), (9,1,1,1)):
    P = [[F(weights[x^y],sum(weights)) for y in S] for x in S]
    chars = [[(-1)**((x & k).bit_count()%2) for x in S] for k in S]
    eig = [sum(P[0][x]*chars[k][x] for x in S) for k in S]
    check(eig[0] == 1 and all(0 <= q < 1 for q in eig[1:]))
    for k,x in product(S,repeat=2):
        check(sum(P[x][y]*chars[k][y] for y in S)==eig[k]*chars[k][x])
    law = {x:{z:P[x][z[0]]*P[x][z[1]] for z in Z} for x in S}
    roots = {x:{z:sqroot(law[x][z]) for z in Z} for x in S}
    for groups in (((0,1,2,3),), ((0,1),(2,3)), ((0,3),(1,2)), ((0,),(1,),(2,),(3,))):
        group = {x:g for g in groups for x in g}
        mix = {g:{z:sum(law[x][z] for x in g)/len(g) for z in Z} for g in groups}
        R = {}
        W = {}
        for g in groups:
            for x,y in product(g, repeat=2):
                R[x,y] = sum(law[x][z]*law[y][z]/mix[g][z] for z in Z)
                H = sum(roots[x][z]*roots[y][z] for z in Z)
                w = {(z,u):roots[x][u]*roots[y][z]/(roots[x][z]*roots[y][u]) for z,u in product(Z,repeat=2)}
                W[x,y] = w
                pairmass = {(z,u):law[x][z]*law[y][u] for z,u in product(Z,repeat=2)}
                check(sum(pairmass[v]*w[v]*w[v] for v in pairmass)==1)
                check(sum(pairmass[v]*w[v] for v in pairmass)==H*H)
                check(R[x,y]>=H*H)
                check(R[x,y]==R[y,x] if (y,x) in R else True)
        for t in (F(1,16),F(1,4),F(1,2),F(1)):
            # The bad event is W<t. Its replica-swapped cost is identical.
            bad = {(x,y):sum(law[x][z]*law[y][u] for z,u in product(Z,repeat=2) if W[x,y][z,u]<t)
                   for g in groups for x,y in product(g,repeat=2)}
            risk = {x:sum((bad[x,y] for y in group[x]), F(0))/len(group[x]) for x in S}
            for x,y in bad:
                check(bad[x,y]==bad[y,x])
                check(R[x,y]>=t*(1-bad[x,y]))
            # Several complete centered vectors (including complex ones).
            for raw in product((-1,0,1),repeat=4):
                vals=[(F(v),F(raw[x^1]-raw[x^2],3)) for x,v in enumerate(raw)]
                mean=avg(vals,[F(1,4)]*4)
                f=[sub(v,mean) for v in vals]
                norm=sum(sqnorm(v) for v in f)/4
                pg={g:avg([f[x] for x in g],[F(1,len(g))]*len(g)) for g in groups}
                retained=sum(sqnorm(pg[group[x]]) for x in S)/4
                residual=sum(sqnorm(sub(f[x],pg[group[x]])) for x in S)/4
                check(norm==retained+residual)
                energy=sum(F(1,8*len(g))*R[x,y]*sqnorm(sub(f[x],f[y]))
                           for g in groups for x,y in product(g,repeat=2))
                posterior=F(0)
                for g in groups:
                    for z in Z:
                        post=[law[x][z]/(len(g)*mix[g][z]) for x in g]
                        mu=avg([f[x] for x in g],post)
                        posterior+=F(len(g),4)*mix[g][z]*sum(w*sqnorm(sub(f[x],mu)) for w,x in zip(post,g))
                check(energy==posterior)
                risknorm=sum(risk[x]*sqnorm(f[x]) for x in S)/4
                check(t*residual<=energy+2*t*risknorm)
                check(t*norm-energy-2*t*risknorm<=t*retained)
                coeff=[avg([tuple(chars[k][x]*v for v in f[x]) for x in S],[F(1,4)]*4) for k in S]
                loss=sum(sqnorm(coeff[k])*(1-eig[k]**2)/(1+eig[k]**2) for k in S)
                check(energy<=loss)
                check(t*residual<=loss+2*t*risknorm)
                for N in (2,4,8):
                    def window(q):
                        return 1+2*sum((1-F(j,N))*q**j for j in range(1,N))
                    # Actual window Rayleigh quotient of retained vector, not a
                    # claimed uniform upper floor. All projected mass is visible.
                    pc=[avg([tuple(chars[k][x]*v for v in pg[group[x]]) for x in S],[F(1,4)]*4) for k in S]
                    wc=sum(window(eig[k])*sqnorm(pc[k]) for k in S)
                    active=[eig[k] for k in S if sqnorm(coeff[k])>0]
                    if active and retained:
                        w=window(min(active))
                        # Spectral low-band projection of p, tested by CS:
                        # w * ||p||^2 <= M ||f||^2 with M=wc/||p||^2.
                        M=wc/retained
                        check(w*retained<=M*norm)
                        check(t*w*norm<=w*loss+2*t*w*risknorm+t*M*norm)

# A pair involution which swaps the observed exterior but leaves latent
# coordinates in place. Marginal densities need not have rational roots;
# directly use conditional Cauchy-Schwarz to check data processing squared.
for weights1,weights2 in product(((1,2,3,4),(4,1,2,3),(1,1,8,1)),repeat=2):
    H0=list(product((0,1),repeat=2))
    p={h:F(w*w,sum(v*v for v in weights1)) for h,w in zip(H0,weights1)}
    q={h:F(w*w,sum(v*v for v in weights2)) for h,w in zip(H0,weights2)}
    a=F(0)
    for z,u in product((0,1),repeat=2):
        cell=[(h,j) for h,j in product(H0,repeat=2) if h[0]==z and j[0]==u]
        # Common denominators cancel for sqrt(product p q p' q').
        local=sum(F(weights1[H0.index(h)]*weights2[H0.index(j)]*
                    weights1[H0.index((j[0],h[1]))]*weights2[H0.index((h[0],j[1]))],
                    sum(v*v for v in weights1)*sum(v*v for v in weights2)) for h,j in cell)
        a+=local
        check(local*local<=sum(p[h]*q[j] for h,j in cell)*sum(p[(j[0],h[1])]*q[(h[0],j[1])] for h,j in cell))
    check(0<=a<=1)

# Window linear floor coefficient: no exponential arithmetic assumed.
for N in range(2,65):
    check(2*sum(F(j)*(1-F(j,N)) for j in range(1,N))==F(N*N-1,3))
    for q in (F(0),F(1,3),F(3,4),F(99,100),F(1)):
        w=1+2*sum((1-F(j,N))*q**j for j in range(1,N))
        check(w>=N-F(N*N-1,3)*(1-q))

# Rare absolute pair event can have large normalized risk: do not replace
# risknorm by the unweighted pair-event probability.
p=F(1,10000)
check(p< F(1,100) and 1-p> F(99,100))
print(f'P23 exact finite controls: {checks} PASS')
