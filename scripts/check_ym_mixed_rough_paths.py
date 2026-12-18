from fractions import Fraction as F
from itertools import product, combinations
from math import comb
ncheck=0
# arbitrary joint masks, including dependent replicas; verify union event bound
for n in range(1,5):
    masks=list(product((0,1),repeat=n))
    for kind in range(3):
        weights=[F(1,4)**sum(x)*F(3,4)**(n-sum(x)) for x in masks]
        pair=[]
        for i,x in enumerate(masks):
            for j,y in enumerate(masks):
                w=weights[i]*weights[j] if kind==0 else (weights[i] if i==j else F(0)) if kind==1 else (weights[i] if j==i else F(0))
                if kind==2: # identical except reverse coordinate order
                    w=weights[i] if y==x[::-1] else F(0)
                if w: pair.append((x,y,w))
        assert sum(w for x,y,w in pair)==1
        for m in range(1,n+1):
            for A in combinations(range(n),m):
                p=sum(w for x,y,w in pair if all(x[i] or y[i] for i in A))
                # 2^m sqrt((1/4)^m)=1; check sharper via split union and squared CS
                for z in product((0,1),repeat=m):
                    t=sum(w for x,y,w in pair if all((x,y)[b][i] for i,b in zip(A,z)))
                    assert t*t<=F(1,4)**m; ncheck+=1
                assert p<=sum(sum(w for x,y,w in pair if all((x,y)[b][i] for i,b in zip(A,z))) for z in product((0,1),repeat=m)); ncheck+=1
# finite deterministic path density and covering, with arbitrary masks and rational toll
for n in range(1,11):
    for x in product((0,1),repeat=n):
        for m in range(1,n+1):
            assert (sum(x)>=m)==any(all(x[i] for i in A) for A in combinations(range(n),m)); ncheck+=1
# conditional regular caps with mask-dependent activations: exact product domination
for p,q,r in product([F(1,5),F(1,2),F(4,5)],repeat=3):
    for a,b in product([F(0),F(1,2),F(1)],repeat=2):
        # rough event probability p; regular rates <=q,r with dependence on rough state
        joint=p*(a*q)*(b*r)
        assert joint<=p*q*r; ncheck+=1
print(f'{ncheck} exact finite controls PASS (not Wilson integration or kernel acceptance)')
