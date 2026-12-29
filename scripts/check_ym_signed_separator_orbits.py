"""Exact orbit-character checks; finite comparators, not Wilson gap tests."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import prod


def run():
    rng = Random(20261206)
    checks = 0
    # Work in Q[zeta]/(1+zeta+zeta^2) for the cyclic tests.
    def mul(a, b):
        return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]-a[1]*b[1])
    def add(a, b):
        return (a[0]+b[0], a[1]+b[1])
    zeta = [(Q(1),Q(0)),(Q(0),Q(1)),(Q(-1),Q(-1))]
    for r in (2,3):
        for k in range(1,5):
            for trial in range(20):
                # Each original positive factor depends on at most one cut.
                # Multiple factors within a cut may have opposing preferences.
                factors = [[[Q(rng.randrange(1,9),rng.randrange(1,5)) for _ in range(r)]
                            for _ in range(3)] for _ in range(k)]
                W = [[prod(f[a] for f in fs) for a in range(r)] for fs in factors]
                chars = [(Q(1),Q(0)),(Q(-1),Q(0))] if r==2 else zeta
                for ell in range(1,r):
                    Z = Q(0); numerator = (Q(0),Q(0))
                    for a in product(range(r),repeat=k):
                        weight = prod(W[j][a[j]] for j in range(k))
                        Z += weight
                        phase = chars[(ell*sum(a))%r]
                        numerator = add(numerator,(weight*phase[0],weight*phase[1]))
                    rhs = (Q(1),Q(0))
                    for w in W:
                        alpha = (Q(0),Q(0))
                        for a in range(r):
                            ch=chars[(ell*a)%r]; alpha=add(alpha,(w[a]*ch[0]/sum(w),w[a]*ch[1]/sum(w)))
                        rhs=mul(rhs,alpha)
                    assert Z==prod(sum(w) for w in W)
                    assert (numerator[0]/Z,numerator[1]/Z)==rhs
                    checks+=2
                if r==2:
                    for fs,w in zip(factors,W):
                        signed=abs(w[0]-w[1])/sum(w)
                        ratios=[max(f)/min(f) for f in fs]
                        absolute=(prod(ratios)-1)/(prod(ratios)+1)
                        assert signed<=absolute
                        checks+=1
    # Strict signed cancellation even when all individual costs are large.
    for M in range(2,52):
        w=[Q(M)*Q(1),Q(1)*Q(M)]
        assert abs(w[0]-w[1])/sum(w)==0
        assert Q(M*M-1,M*M+1)>0
        checks+=2
    # Product of independent stationary, positive binary Markov chains.
    # Hellinger coefficient of true and swapped two-replica step laws.
    for p in (Q(1,10),Q(1,5),Q(1,4),Q(1,3),Q(2,5)):
        q=1-2*p
        def P(x,y): return 1-p if x==y else p
        laws=[]
        for x,u,y,v in product(range(2),repeat=4):
            a=P(x,y)*P(u,v)/4; b=P(x,v)*P(u,y)/4
            # sqrt(a*b) is rational for this model.
            from math import isqrt
            ab=a*b; root=Q(isqrt(ab.numerator),isqrt(ab.denominator))
            assert root*root==ab
            laws.append((a,b,root)); checks+=1
        rho=sum(c for a,b,c in laws)
        assert rho==1-q*q/2 and rho<1
        checks+=1
        for V in range(1,5):
            overlap=sum(min(prod(z[0] for z in zs),prod(z[1] for z in zs)) for zs in product(laws,repeat=V))
            assert overlap<=rho**V
            checks+=1
    print(f'{checks} exact rational assertions PASS')


if __name__=='__main__':
    run()
