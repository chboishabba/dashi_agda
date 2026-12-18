from fractions import Fraction as F
from itertools import product, combinations
import numpy as np
from scipy.special import ive
from scipy.integrate import quad

# Exact conditional product ANOVA on an exterior-dependent two-state fixture.
count=0
for M in (4,6):
    for bias in (F(1,4),F(1,2),F(3,4)):
        states=list(product((-1,1),repeat=M)); r=2*bias-1
        def w(x):
            p=F(1)
            for a in x: p*=bias if a==1 else 1-bias
            return p
        def avg(f): return sum(w(x)*f(x) for x in states)
        def mark(x): return sum(1-x[i]*x[j] for i,j in combinations(range(M),2))/F(M)
        mean=F(M-1,2)*(1-r*r)
        def unary(x,i): return -F(M-1,M)*r*(x[i]-r)
        def pair(x,i,j): return -(x[i]-r)*(x[j]-r)/M
        assert avg(mark)==mean; count+=1
        for x in states:
            assert mark(x)==mean+sum(unary(x,i) for i in range(M))+sum(pair(x,i,j) for i,j in combinations(range(M),2)); count+=1
        assert avg(lambda x:(mark(x)-mean)**2)==sum(avg(lambda x:unary(x,i)**2) for i in range(M))+sum(avg(lambda x:pair(x,i,j)**2) for i,j in combinations(range(M),2)); count+=1
# Actual SU(2) one-link Haar integral, independent numerical quadrature vs Bessel ratio.
num=0
for k in (0.1,0.5,1,2,5,10,30,100,300,1000):
    # y=k(1-q0); truncate only the numerically negligible exponential tail.
    upper=min(2*k,100)
    z=quad(lambda y:np.exp(-y)*np.sqrt(y*(2-y/k)),0,upper,epsabs=1e-11)[0]
    v=quad(lambda y:y*np.exp(-y)*np.sqrt(y*(2-y/k)),0,upper,epsabs=1e-11)[0]
    r=ive(2,k)/ive(1,k)
    assert abs(r-(1-v/(k*z)))<1e-8; num+=1
    if k>=1: assert abs(k*k*(1-r)-1.5*k)<2; num+=1
# Quaternion-vector conditional mean and radial/orientation decomposition.
rng=np.random.default_rng(369)
for M in (4,6):
    for beta in (1,10,100):
        for _ in range(20):
            u=rng.normal(size=(M,4)); u/=np.linalg.norm(u,axis=1)[:,None]
            k=beta*rng.uniform(0.1,6,size=M); r=ive(2,k)/ive(1,k); v=r[:,None]*u
            a=beta/M*sum(1-v[i]@v[j] for i,j in combinations(range(M),2))
            b=beta/M*sum((1-r[i]*r[j])+r[i]*r[j]*(1-u[i]@u[j]) for i,j in combinations(range(M),2))
            c=beta/(2*M)*(M*M-np.sum(1-r*r)-np.linalg.norm(v.sum(axis=0))**2)
            assert np.allclose([a,b],[c,c],rtol=1e-12,atol=1e-12); num+=1
print(f'PASS {count} exact rational controls; {num} numerical controls (one-link SU(2) quadrature and vector identities)')
