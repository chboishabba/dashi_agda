"""Exact rational folded-transfer checks, not a Wilson-law proof."""
from fractions import Fraction as F
from itertools import combinations, product
count=0
xs=[F(1,8),F(1,4),F(1,2),F(3,4),F(7,8),F(15,16)]
for a,b in combinations(xs,2):
    for m in (4,8,16,32):
        for s in range(m):
            wa=lambda x,t:x**(m-t)+x**(m+t)
            # a<b means energy(a)>energy(b); larger midpoint distance tilts toward a.
            assert wa(a,s+1)*wa(b,s)>=wa(b,s+1)*wa(a,s);count+=1
        for p,q in product((1,2,5),repeat=2):
            lam=lambda x:x+1/x-2
            ratio=lambda t:(p*wa(a,t)*lam(a)+q*wa(b,t)*lam(b))/(p*wa(a,t)+q*wa(b,t))
            for s in range(m):
                assert ratio(s+1)>=ratio(s);count+=1
print(count,'exact periodic ratio assertions PASS')
