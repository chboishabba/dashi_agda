from fractions import Fraction as Q
from random import Random
from itertools import combinations

rng=Random(369410)
checks=0
for n in (2,3,5,10,20):
    for _ in range(100):
        # q_i here are T-th powers of normalized excited eigenvalues.
        raw=[rng.randrange(1,100) for i in range(n)]
        D=Q(rng.randrange(1,201),100000)
        q=[D*Q(x,sum(raw)) for x in raw]
        D2=sum(x*x for x in q)
        delta=1-(1+D2)/(1+D)**2
        R=sum(q[i]*q[j] for i,j in combinations(range(n),2))/D
        assert 0<=R<=D/2; checks+=1
        assert delta==2*D*(1+R)/(1+D)**2; checks+=1
        assert Q(1)/(1+D)**2<=delta/(2*D)<=1; checks+=1
        # derivative divided by T, with arbitrary signed excitation scores
        c=[Q(rng.randrange(-100,101),13) for i in q]
        Dp=sum(x*y for x,y in zip(q,c))
        D2p=2*sum(x*x*y for x,y in zip(q,c))
        Rp=((2*D*Dp-D2p)*D-(D*D-D2)*Dp)/(2*D*D)
        deltap=2*(1+D2)*Dp/(1+D)**3-D2p/(1+D)**2
        assert deltap/delta==Dp/D+Rp/(1+R)-2*Dp/(1+D); checks+=1
        c1=Dp/D
        c2=sum(q[i]*q[j]*(c[i]+c[j]) for i,j in combinations(range(n),2))/(D*R)
        assert Rp==R*(c2-c1); checks+=1
        # direct normalized eigenstate-pair response minus normalization
        p=[Q(1)/(1+D)]+[x/(1+D) for x in q]
        b=[Q(0)]+c
        odd=sum(p[i]*p[j]*(b[i]+b[j]) for i,j in combinations(range(n+1),2))/(delta/2)
        ordinary=sum(x*y for x,y in zip(p,b))
        assert deltap/delta==odd-2*ordinary; checks+=1
        assert odd==(c1+R*c2)/(1+R); checks+=1
        # Rational endpoint corrections for all D in admitted strip.
        assert 1-delta/(2*D)<=2*D; checks+=1
        assert R/(1+R)<=Q(1,1000); checks+=1
print(f'{checks} exact Fraction assertions PASS')
