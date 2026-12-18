from itertools import product
from random import Random
from sympy import GF
from sympy.polys.matrices import DomainMatrix

def ev(row, mon, x):
    return sum(a*(1 if not m else x[m[0]] if len(m)==1 else x[m[0]]*x[m[1]]) for a,m in zip(row,mon))%3

def rref(A, cols):
    if not A:return [], ()
    dm=DomainMatrix.from_list(A,GF(3))
    R,p=dm.rref()
    return [[int(a)%3 for a in row] for row in R.to_list()],p

rng=Random(369114); systems=points=sections=hidden=0
for n in range(1,6):
    mon=[(i,j) for i in range(n) for j in range(i,n)]+[(i,) for i in range(n)]+[()]
    qn=n*(n+1)//2
    X=list(product(range(3),repeat=n))
    for _ in range(48):
        F=[[rng.randrange(3) for m in mon] for k in range(1+rng.randrange(7))]
        if _%3==0:
            F.append(F[0][:qn]+[rng.randrange(3) for j in range(n+1)])
        R,p=rref(F,len(mon))
        H=[row[qn:] for row in R if any(row) and not any(row[:qn])]
        hidden+=len(H)
        # Direct pointwise independent affine section; retain every original row.
        L=[x for x in X if all((sum(a*b for a,b in zip(row[:-1],x))+row[-1])%3==0 for row in H)]
        for x in X:
            actual=all(ev(row,mon,x)==0 for row in F)
            assert actual==all(ev(row,mon,x)==0 for row in R)
            assert actual==(x in L and all(ev(row,mon,x)==0 for row in F))
            points+=1
        # Verify L is exactly the affine section from independent RREF.
        if L:
            B,bp=rref(H,n+1); piv={j:B[i] for i,j in enumerate(bp) if j<n}
            free=[j for j in range(n) if j not in piv]; S=set()
            for z in product(range(3),repeat=len(free)):
                x=[0]*n
                for i,a in zip(free,z):x[i]=a
                for i in reversed(sorted(piv)):
                    row=piv[i];x[i]=(-row[-1]-sum(row[j]*x[j] for j in range(i+1,n)))%3
                S.add(tuple(x));sections+=1
            assert S==set(L)
        systems+=1
# Native balanced fibre pullback, independent of source polynomial encoding.
pullbacks=0
for a,b,h,z,d in product((-1,0,1),repeat=5):
    t=(a*z+b+h)%3
    assert (t*t%3==d%3)==((d==0 and t==0) or (d==1 and t!=0))
    pullbacks+=1
# Three-bit domain intersections preserve exact admissible values.
masks=0
for a,b in product(range(8),repeat=2):
    assert {x for x in range(3) if (a&b)>>x&1}==({x for x in range(3) if a>>x&1}&{x for x in range(3) if b>>x&1})
    masks+=1
print(dict(systems=systems,points=points,sections=sections,affine_rows=hidden,square_pullbacks=pullbacks,unary_masks=masks))
