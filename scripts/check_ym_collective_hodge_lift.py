from fractions import Fraction as F
from itertools import product
from random import Random

rng=Random(369)
checks=0
# Exact spectral integration: lambda * integral_lambda^tau t^-2 dt.
for k in range(1,65):
    lam=F(1,2**k)
    for j in range(0,k+1):
        tau=F(1,2**j)
        assert lam*(1/lam-1/tau)==1-lam/tau
        assert 0<=1-lam/tau<=1
        checks+=2
# A finite covariance contraction K=T P T^T; use rational projection P
# onto the complement of a constant and arbitrary signed translated weights.
for L in (5,7,11,17):
    for trial in range(15):
        h=[F(rng.randrange(-4,5),8) if j<4 else F(0) for j in range(L)]
        alpha=[F(rng.randrange(-5,6),7) for j in range(L)]
        eps=F(1,L**2)
        # K=P+eps*11^T, actual PSD comparator plus maximal entry error.
        total=F(0)
        for l in range(L):
            w=[alpha[e]*h[(l-e)%L] for e in range(L)]
            q=sum(x*x for x in w)-sum(w)**2/L+eps*sum(w)**2
            assert 0<=q<=sum(x*x for x in w)+eps*sum(abs(x) for x in w)**2
            total+=q; checks+=1
        assert total<=(sum(x*x for x in h)+eps*sum(abs(x) for x in h)**2)*sum(x*x for x in alpha)
        checks+=1
# Exact adjoint contact in a correlated finite Gibbs fixture. Single-link
# centered residual is a discrete analogue of local divergence, not SU2.
for L in (4,5,6):
    states=list(product((-1,1),repeat=L))
    weights={x: F(2)**sum(x[j]*x[(j+1)%L] for j in range(L)) for x in states}
    Z=sum(weights.values()); p={x:v/Z for x,v in weights.items()}
    def E(f): return sum(p[x]*f(x) for x in states)
    def flip(x,i): return x[:i]+(-x[i],)+x[i+1:]
    def div(x,i):
        y=flip(x,i)
        return F(x[i])- (p[x]*x[i]+p[y]*y[i])/(p[x]+p[y])
    for i,j in product(range(L),repeat=2):
        if i==j or (i-j)%L in (1,L-1): continue
        assert E(lambda x:div(x,i)*x[j])==0
        assert E(lambda x:div(x,i)*div(x,j))==0
        assert E(lambda x:x[i]*x[j])==E(lambda x:(x[i]-div(x,i))*(x[j]-div(x,j)))
        checks+=3
print(f'PASS {checks} exact rational controls (spectral integral, collective lift norm, separated contact)')
