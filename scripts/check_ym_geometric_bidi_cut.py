from fractions import Fraction as F
from itertools import product
from math import sqrt
import numpy as np

checks=0
def check(x):
 global checks
 assert x
 checks+=1


def check_same_witness_dual_lower_bound():
    """Exact Cauchy reduction for the geometric forward producer.

    A same-witness dual vector with pairing at least a*D and squared cost at
    most K*D forces projected Gram cost at least (a*a/K)*D.  This checks only
    the algebraic producer contract; constructing that dual vector physically
    remains an open P0 obligation.
    """
    fixtures = (
        (F(1, 8), F(3, 2), F(7, 5), F(2, 1)),
        (F(2, 9), F(5, 4), F(11, 6), F(3, 2)),
        (F(3, 10), F(7, 3), F(5, 2), F(9, 4)),
        (F(1, 3), F(9, 5), F(13, 7), F(5, 3)),
    )
    local = 0
    for a, D, K, pairing in fixtures:
        norm_sq = K * D
        cost = pairing * pairing / norm_sq
        gram = cost + F(1, 17)
        lower = a * a / K * D
        assert pairing >= a * D
        assert pairing * pairing <= cost * norm_sq
        # This is the actual monotonic Cauchy step, rather than a fixture
        # assertion: (aD)^2/(KD) <= pairing^2/(KD).
        assert (a * D) * (a * D) / norm_sq <= cost
        assert lower <= cost
        assert lower <= gram
        local += 5
    return local
# Exact physical contrast algebra, including zero/near-equal positive ratios.
for a,b in product([F(1,100),F(1,2),F(99,100),F(1)],repeat=2):
 c=(a-b)/(a+b); e=(a-b)**2/(a*b)
 check(e==4*c*c/(1-c*c));check(e>=4*c*c)
# Noncommuting observation and retention: both are arbitrary orthogonal
# projections/contractions, not functions of the physical contrast.
rng=np.random.default_rng(137)
for n in [2,3,5,9]:
 for _ in range(100):
  O=np.linalg.qr(rng.normal(size=(n,n)))[0]
  P=O[:,:n//2]@O[:,:n//2].T
  W=np.linalg.qr(rng.normal(size=(n,n)))[0]
  T=np.diag(rng.uniform(0,1,n))@W.T
  x=rng.normal(size=n);D=x@x
  eps=np.linalg.norm(T@(np.eye(n)-P),2)
  B0=np.eye(n)-T.T@T;B1=P@T.T@T@P
  e0=x@B0@x;e1=x@B1@x
  check(e0>=-1e-10 and e1>=-1e-10)
  check(abs(e0+e1-D)<=2*eps*D+1e-9)
  # arbitrary diagonal positive commuting left/right on the physical HS chart
  l=rng.uniform(.01,1,n);r=rng.uniform(.01,1,n);C=(l-r)/(l+r)
  z=rng.normal(size=n);q=np.linalg.norm(C*x)**2/D
  for B in [B0,B1]:
   res=B@x-(l-r)*z
   M=np.linalg.norm((l+r)*z)/sqrt(D);eta=np.linalg.norm(res)/sqrt(D)
   check(x@B@x/D<=M*sqrt(q)+eta+1e-9)
   check(abs(z@((l-r)*x)-((l+r)*z)@(C*x))<1e-9)
# Relative holonomy polarization, exact arbitrary quaternion components
for a,b,c,d in product(range(-2,3),repeat=4):
 p=(F(a),F(b),F(c));q=(F(d),F(a-b),F(c+d));dot=sum(u*v for u,v in zip(p,q));norm=lambda v:sum(x*x for x in v)
 plus=tuple(u+v for u,v in zip(p,q));minus=tuple(u-v for u,v in zip(p,q))
 check(norm(plus)-norm(minus)==4*dot)
print('same-witness geometric dual lower-bound contract:',
      check_same_witness_dual_lower_bound(),
      'exact rational checks PASS')
print(checks,'checks PASS (exact rational plus floating point noncommuting matrix controls)')
