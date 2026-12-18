from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(369410)
checks = 0

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def power(a,n):
    z=[[Q(i==j) for j in range(len(a))] for i in range(len(a))]
    for _ in range(n): z=mm(z,a)
    return z

for n in (2,3,4):
    for _ in range(20):
        # Positive symmetric stochastic kernel with uniform Perron state.
        # Squaring a strictly positive symmetric stochastic matrix ensures PSD.
        k=[[Q(0) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i):
                k[i][j]=k[j][i]=Q(rng.randrange(1,10),20*n)
        for i in range(n): k[i][i]=1-sum(k[i])
        k=mm(k,k)
        for L in (1,2,3):
            H=power(k,L); A=mm(H,H); D=sum(A[i][i] for i in range(n))-1
            assert D>0; checks+=1
            b=[Q(rng.randrange(-15,16),7) for i in range(n)]
            rows=[]
            for p in product(range(n),repeat=L+1):
                w=Q(1)
                for i,j in zip(p,p[1:]): w*=k[i][j]
                i,j=p[0],p[-1]
                mu=w*H[i][j]/(1+D)
                g0=(1+D)/(n*H[i][j])
                ge=(1+D)/D*(1-Q(1,n)/H[i][j])
                rows.append((p,mu,g0,ge))
            def E(fn): return sum(mu*fn(p,g0,ge) for p,mu,g0,ge in rows)
            assert E(lambda p,u,v:1)==1; checks+=1
            assert E(lambda p,u,v:u)==E(lambda p,u,v:v)==1; checks+=1
            assert E(lambda p,u,v:u*u)==1+D; checks+=1
            assert E(lambda p,u,v:v*v)==(1+D)/D; checks+=1
            assert E(lambda p,u,v:u*v)==0; checks+=1
            assert E(lambda p,u,v:(v-u)**2)==(1+D)**2/D; checks+=1
            b0=sum(b)/n; be=sum((A[i][i]-Q(1,n))*b[i] for i in range(n))/D
            for t in range(L+1):
                assert E(lambda p,u,v:u*b[p[t]])==b0; checks+=1
                assert E(lambda p,u,v:v*b[p[t]])==be; checks+=1
            # Conditional projection of an interior score to endpoints.
            S=lambda p:sum(b[x] for x in p[:-1])/L
            means={}; masses={}
            for p,mu,u,v in rows:
                key=(p[0],p[-1]); masses[key]=masses.get(key,0)+mu
                means[key]=means.get(key,0)+mu*S(p)
            for key in means: means[key]/=masses[key]
            assert E(lambda p,u,v:(v-u)*(S(p)-means[(p[0],p[-1])]))==0; checks+=1
            assert E(lambda p,u,v:(v-u)*S(p))==be-b0; checks+=1
            bad=lambda p:p[0]==0 and p[-1]==n-1
            eps=E(lambda p,u,v:int(bad(p)))
            err=E(lambda p,u,v:(v-u)*S(p)*int(bad(p)))
            assert err*err<=(1+D)**2/D*max(abs(x) for x in b)**2*eps; checks+=1
print(f'{checks} exact rational assertions PASS')
