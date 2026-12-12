from fractions import Fraction as Q
from random import Random
from itertools import product
rng=Random(369)
checks=0
for n in (5,7,9):
    for trial in range(40):
        c=[Q(1),Q(3,4),Q(3,4)]+[Q(rng.randrange(1,7),10) for _ in range(n-3)]
        B=[[Q(0) for _ in c] for _ in c]
        for i,j in product(range(n),repeat=2):
            if i<j and not (i in (1,2) and j in (1,2)):
                B[i][j]=B[j][i]=Q(rng.randrange(-5,6),7)
        norm2=max(sum(abs(x) for x in row) for row in B)**2
        def trace2(t):
            return t*sum(c[i]**t*sum(x*x for x in B[i]) for i in range(n))+t*sum(sum(c[i]**(t-1-k)*c[j]**(k+1) for k in range(t-1))*B[i][j]**2 for i,j in product(range(n),repeat=2))
        def cluster2(t,inds):
            p=set(inds)
            return t*sum(c[i]**t*sum((c[i]+c[j])/(c[i]-c[j])*B[i][j]**2 for j in range(n) if j not in p) for i in p)
        for t in (3,5,8):
            fp=[t*c[i]**(t-1) if i>=3 else Q(0) for i in range(n)]
            def dd(i,j):
                if c[i]!=c[j]: return (fp[i]-fp[j])/(c[i]-c[j])
                return t*(t-1)*c[i]**(t-2) if i>=3 else Q(0)
            h2=sum(fp[i]*c[i]*sum(x*x for x in B[i]) for i in range(n))+sum(dd(i,j)*c[i]*c[j]*B[i][j]**2 for i,j in product(range(n),repeat=2))
            assert trace2(t)==cluster2(t,[0])+cluster2(t,[1,2])+h2; checks+=1
            tail=sum(x**t for x in c[3:]); gap=c[1]-max(c[3:])
            assert abs(h2)<=(t+2*t*(t-1)+2*t/gap)*norm2*tail; checks+=1
            # vacuum-normalized trace second derivative
            z=sum(x**t for x in c)
            v=cluster2(1,[0]); q2=cluster2(t,[1,2])-t*v*2*c[1]**t
            assert trace2(t)-t*v*z==q2+h2-t*v*tail; checks+=1
            assert abs(h2-t*v*tail)<=(t+2*t*(t-1)+2*t/gap+t*abs(v))*max(norm2,Q(1))*tail; checks+=1
assert Q(-7,60)+12*Q(1,84)==Q(11,420); checks+=1
print(checks,'exact Fraction assertions PASS')
