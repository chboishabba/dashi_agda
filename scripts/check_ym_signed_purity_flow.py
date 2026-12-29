from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(369)
checks = 0

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def mp(a,n):
    z = [[Q(i==j) for j in range(len(a))] for i in range(len(a))]
    for _ in range(n): z = mm(z,a)
    return z
def tr(a): return sum(a[i][i] for i in range(len(a)))

# K is entrywise positive and PSD. B diagonal. K'=(BK+KB)/2.
# All trace derivatives are computed by literal product rule, not the formula tested.
for n in (2,3,4,5):
    for _ in range(20):
        h = [[Q(rng.randrange(1,9),rng.randrange(1,5)) for j in range(n+1)] for i in range(n)]
        k = mm(h,list(zip(*h)))
        b = [Q(rng.randrange(-8,9),4) for i in range(n)]
        dk = [[(b[i]+b[j])*k[i][j]/2 for j in range(n)] for i in range(n)]
        for t in (2,3,4):
            a = mp(k,t); a2=mm(a,a); z=tr(a); z2=tr(a2)
            dz=sum(tr(mm(mm(mp(k,j),dk),mp(k,t-1-j))) for j in range(t))
            dz2=sum(tr(mm(mm(mp(k,j),dk),mp(k,2*t-1-j))) for j in range(2*t))
            delta=1-z2/z**2
            dd=2*z2*dz/z**3-dz2/z**2
            pi=[a[i][i]/z for i in range(n)]
            w=[[1-a[i][j]**2/(a[i][i]*a[j][j]) for j in range(n)] for i in range(n)]
            expect=sum(pi[i]*pi[j]*w[i][j] for i,j in product(range(n),repeat=2))
            assert expect==delta; checks+=1
            mu=sum(pi[i]*b[i] for i in range(n))
            mu2=sum(a2[i][i]*b[i]/z2 for i in range(n))
            assert dd==2*t*(1-delta)*(mu-mu2); checks+=1
            odd=sum(pi[i]*pi[j]*w[i][j]*(b[i]+b[j]) for i,j in product(range(n),repeat=2))
            assert dd==t*(odd-2*delta*mu); checks+=1
            if delta:
                assert dd/delta==t*(odd/delta-2*mu); checks+=1
            # Prefix coordinate decomposition for local score; conditional projection on x.
            wbar=[sum(pi[j]*w[i][j] for j in range(n)) for i in range(n)]
            assert dd==2*t*sum(pi[i]*(wbar[i]-delta)*(b[i]-mu) for i in range(n)); checks+=1
            varw=sum(pi[i]*(wbar[i]-delta)**2 for i in range(n))
            varb=sum(pi[i]*(b[i]-mu)**2 for i in range(n))
            assert dd**2<=4*t*t*varw*varb; checks+=1
            assert varw<=delta*(1-delta); checks+=1
# Strictly positive PSD matrices. Diagonal tilt amplifies a nearly absent sector.
for n in range(4,31):
    k=[[Q(1),Q(1,n**4)],[Q(1,n**4),Q(1,n*n)]]
    l=[[Q(1),Q(1,n**3)],[Q(1,n**3),Q(1)]]
    def impurity(k):
        a=mp(k,n); return 1-tr(mm(a,a))/tr(a)**2
    assert impurity(k)<Q(1,n**4); checks+=1
    assert impurity(l)>Q(2,5); checks+=1
print(f'{checks} exact rational assertions PASS')
