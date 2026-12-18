from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict

checks = 0
# Original four-dimensional plaquette incidence on nondivisible periodic grids.
for L,b in ((4,2),(5,2),(6,3),(7,3)):
    points=list(product(range(L),repeat=4))
    def cell(x):
        return None if any(v%b==0 for v in x) else tuple(v//b for v in x)
    def step(x,i):
        return tuple((v+(j==i))%L for j,v in enumerate(x))
    incident=defaultdict(set)
    for x in points:
        for i,j in combinations(range(4),2):
            row=((x,i),(step(x,i),j),(step(x,j),i),(x,j))
            cells={cell(y) for y,_ in row}-{None}
            assert len(cells)<=1; checks+=1
            for edge in row:
                if cell(edge[0]) is None:
                    incident[edge].update(cells)
    for edge,cells in incident.items():
        assert len(cells)<=6; checks+=1
    k={edge:F((sum(edge[0])+edge[1])%7-3,5) for edge in incident}
    assert sum(len(cells)*k[edge]**2 for edge,cells in incident.items())<=6*sum(v*v for v in k.values()); checks+=1

# Exact periodic Gaussian Schur complement and normalized cell mean countercontrol.
# This is a scalar Gaussian comparator, NOT the Wilson measure.
for b in (2,4,8,16,32):
    r=1-F(1,b*b); rho=r**b
    for K in (4,5):
        N=K*b; c=r**-1-r
        def cov(j):
            j%=N
            return (r**j+r**(N-j))/((1-r**N)*c)
        for j in range(N):
            assert (r+r**-1)*cov(j)-cov(j-1)-cov(j+1)==int(j==0); checks+=1
        diag=c*(1+rho*rho)/(1-rho*rho)
        off=c*rho/(1-rho*rho)
        for j in range(K):
            assert diag*cov(b*j)-off*(cov(b*(j-1))+cov(b*(j+1)))==int(j==0); checks+=1
        u=r**(b//2)/(1+rho)
        for j in range(K):
            assert cov(b//2-b*j)==u*(cov(-b*j)+cov(b-b*j)); checks+=1
        # Exact variance and covariance of consecutive conditional midpoint means.
        v=2*u*u*(cov(0)+cov(b))
        w=u*u*(cov(0)+2*cov(b)+cov(2*b))
        assert 0<w<v; checks+=1
        assert 1-w/v <= 1-rho; checks+=1
        # Rate-one singleton heat-bath Rayleigh quotient of the sum of retained sites.
        energy=K/diag; variance=K/(diag-2*off)
        assert energy/variance==(1-rho)**2/(1+rho*rho); checks+=1
        assert energy/variance<=F(1,b*b); checks+=1
        # Neighbor conditional Gaussian pair correlation and its row sum.
        assert 2*off/diag==2*rho/(1+rho*rho); checks+=1
        assert 1-2*off/diag==energy/variance; checks+=1
print(f'PASS {checks} exact rational/integer controls')
