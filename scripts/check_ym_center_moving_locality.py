"""Exact finite partial-shared replica derivative controls, not Wilson equilibrium."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import comb


def run():
    count = 0
    def ck(ok):
        nonlocal count
        assert ok, count
        count += 1

    # State = quotient q, local sign h, exterior sign k. The common local
    # quotient is fixed. The second quotient coordinate can differ.
    states = list(product(range(2), (-1, 1), (-1, 1)))
    rng = Random(408)
    for trial in range(96):
        # On the good sector the local sign is exchangeable, while the
        # outside partition and score can be arbitrarily q-dependent.
        # Mixed sign coupling is allowed in adverse fixtures; classify
        # those pairs as bad rather than silently dropping their score.
        coupled = trial % 2
        a0, a1 = rng.randrange(-3, 4), rng.randrange(-3, 4)
        exterior = [rng.randrange(-3, 4) for _ in range(2)]
        scores = {i: a0*i[1] + exterior[i[0]]*i[2] + coupled*a1*i[1]*i[2] for i in states}
        base = {i: F(2)**(i[0]+2*i[2]+coupled*i[1]*i[2]) for i in states}
        weights = {i: base[i]*F(2)**scores[i] for i in states}
        Z = sum(weights.values())
        p = {i: weights[i]/Z for i in states}
        f = {i: F(i[1]) for i in states}
        g = [F(rng.randrange(-4,5)), F(rng.randrange(-4,5))]
        A = sum(p[i]*scores[i] for i in states)
        M = sum(p[i]*f[i] for i in states)
        Mp = sum(p[i]*(f[i]-M)*(scores[i]-A) for i in states)
        pq = [sum(p[i] for i in states if i[0]==q) for q in range(2)]
        mq = [sum(p[i]*f[i] for i in states if i[0]==q)/pq[q] for q in range(2)]
        aq = [sum(p[i]*scores[i] for i in states if i[0]==q)/pq[q] for q in range(2)]
        mqp = [sum(p[i]*(f[i]-mq[q])*(scores[i]-aq[q]) for i in states if i[0]==q)/pq[q] for q in range(2)]
        T = sum(pq[q]*(mq[q]-M)*g[q] for q in range(2))
        Tp = sum(pq[q]*g[q]*(mqp[q]-Mp+(mq[q]-M)*(aq[q]-A)) for q in range(2))
        pair = pairp = badp = bad = bad_d = F(0)
        for i,j in product(states, repeat=2):
            # Swap only the local center sign, keep both quotient arrays.
            ii,jj = (i[0],j[1],i[2]), (j[0],i[1],j[2])
            ck((ii[0],jj[1],ii[2]) == i and (jj[0],ii[1],jj[2]) == j)
            good = not coupled or i[2]==j[2] or i[1]==j[1]
            term = p[i]*p[j]*(f[i]-f[j])*(g[i[0]]-g[j[0]])/2
            score = scores[i]+scores[j]-2*A
            pair += term; pairp += term*score
            if good:
                ck(p[i]*p[j]==p[ii]*p[jj])
                ck(scores[i]+scores[j]==scores[ii]+scores[jj])
                ck((f[ii]-f[jj])*(g[ii[0]]-g[jj[0]])==-(f[i]-f[j])*(g[i[0]]-g[j[0]]))
            else:
                badp += p[i]*p[j]; bad += term; bad_d += term*score
        ck(T==pair==bad)
        ck(Tp==pairp==bad_d)
        BA=max(abs(x) for x in scores.values()); BG=max(abs(x) for x in g)
        ck(abs(T)<=2*BG*badp)
        ck(abs(Tp)<=8*BG*BA*badp)
        # Dual sign test yields L1 localization and derivative locality.
        def sign(x): return (x>0)-(x<0)
        for derivative in [False, True]:
            diff=[(mqp[q]-Mp) if derivative else (mq[q]-M) for q in range(2)]
            gg=[sign(x) for x in diff]
            dual=sum(pq[q]*diff[q]*gg[q] for q in range(2))
            ck(dual==sum(pq[q]*abs(diff[q]) for q in range(2)))
            ck(dual <= (12*BA if derivative else 2)*badp)
        if not coupled:
            ck(mq[0]==mq[1]==M)
            ck(mqp[0]==mqp[1]==Mp)
    # Exact Leibniz recurrence for derivative density budgets.
    C=[1]
    for n in range(1,9):
        C.append(sum(comb(n-1,k)*C[k]*2**(n-k) for k in range(n)))
        ck(C[n]>0)
    print(f'PASS: {count} exact rational assertions')


if __name__=='__main__':
    run()
