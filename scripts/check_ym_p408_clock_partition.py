"""Rational plateau-mask and clock-alignment controls (not smoothness or gap tests)."""
from fractions import Fraction as Q
from itertools import product

checks = 0
def check(ok):
    global checks
    assert ok
    checks += 1

def dist(x,y,p):
    d=(x-y)%p
    return min(d,p-d)

def masks(x,ell,q):
    # Piecewise linear plateau fixture; analytical proof uses smooth plateaux.
    r=ell/(8*q)
    a=[max(Q(0),min(Q(1),2-dist(x,j*ell/q,ell)/r)) for j in range(q)]
    return [1-sum(a)]+a

for q in (3,4,5):
    ell=Q(1,3); step=3*ell
    pts=[Q(i,120*q) for i in range(-10*q,10*q+1)]
    for x in pts:
        a=masks(x,ell,q)
        check(sum(a)==1 and min(a)>=0)
        check(sum(v>0 for v in a[1:])<=1)
        for n in (0,1,3,11):
            check(masks(x+n*step,ell,q)==a)
        for j,v in enumerate(a):
            if v:
                for k in range(q):
                    if j!=k+1:
                        check(dist(x,k*ell/q,ell)>=ell/(8*q))
    # Independent coordinate selections, 2 marks, q >=3.
    for forbidden in product(range(q+1),repeat=4):
        for other in ((0,0,0,0),(1,2,3,1),(q,q,q,q)):
            safe=[next(k for k in range(q) if k+1 not in (a,b)) for a,b in zip(forbidden,other)]
            check(all(k+1 not in (a,b) for k,a,b in zip(safe,forbidden,other)))

# Fixed period then refinement: actual nondivisible integer grid with
# one shortened seam outside the lifted mark intervals. Mesh rounding
# and time shift drift are paid by a fixed positive physical guard.
for q in (3,5):
    ell=Q(1,3); r=ell/(8*q)
    for n in (0,2,7):
        period=Q(2*n+8); origin=-period/2
        # origin is a multiple of ell; all test anchors in its interior.
        for den in (20003,40009):
            a=1/(Q(den)+Q(1,7)); L=int(period/a); b=int(ell/a); shift=int(1/a)
            for j in range(q):
                o=round(Q(j*b,q)); planes=list(range(o,L,b))
                # no near-end seam in the actual lifted support
                for x,k in ((Q(-1,7),0),(Q(1,9),0),(Q(1,9),n),(Q(1,9),n+1)):
                    l=round((x-origin)/a)+k*shift
                    if dist(x,j*ell/q,ell)>=r:
                        check(min(dist(l,p,L) for p in planes)>4)
            check(0<1-shift*a<a)

# Finite calibrated sum: same weights at both temporal placements.
for q in (3,4,5):
    a=masks(Q(7,101),Q(1,3),q); b=masks(Q(3,79),Q(1,3),q)
    for scale in (1,10**6):
        for F,G,H in ((2,4,-3),(-5,0,7)):
            check(sum(scale**2*x*y*F*(G-H) for x in a for y in b)==scale**2*F*(G-H))
# Exact physical-form synthesis for a positive finite heat comparator.
# Arbitrary signed word pieces; no uniform conditioning or cross bound needed.
for q1,q2 in ((Q(1,2),Q(3,4)),(Q(99,100),Q(999,1000))):
    for n in range(12):
        for u,v,z in product(((-2,3),(0,1),(3,-1)),repeat=3):
            def d(w): return (1-q1)*q1**n*w[0]**2+(1-q2)*q2**n*w[1]**2
            total=tuple(sum(t[i] for t in (u,v,z)) for i in (0,1))
            check(d(total)<=3*sum(map(d,(u,v,z))))
print(f'{checks} exact assertions PASS')
