from fractions import Fraction as F
from itertools import product
from math import factorial
import sympy as s

def parts(items):
    if not items:
        yield (); return
    a,*rest=items
    for p in parts(rest):
        yield ((a,),)+p
        for j in range(len(p)):
            yield p[:j]+((a,)+p[j],)+p[j+1:]

def cumulant(m, ids):
    return sum((-1)**(len(p)-1)*factorial(len(p)-1)*prod(m(tuple(b)) for b in p) for p in parts(list(ids)))
def prod(xs):
    out=F(1)
    for x in xs: out*=x
    return out
checks=0
for seed in range(1,9):
    # finite interacting rational product-base surrogate, not Haar
    states=list(product((-1,0,1), repeat=3))
    p0={-1:F(1,4),0:F(1,2),1:F(1,4)}; tail={-1:F(1,2),0:F(0),1:F(1,2)}
    def mark(x,i): return (x[i%3]+seed*x[(i+1)%3]**2+i*x[0]*x[2])
    def raw(us, ids):
        return sum(prod((1-u)*p0[xj]+u*tail[xj] for u,xj in zip(us,x))*(2+seed+(x[0]+x[1])**2+x[1]*x[2]+2)*prod(mark(x,i) for i in ids) for x in states)
    for eps in [F(0),F(1,7),F(1,3)]:
        for bits in product((0,1),repeat=4):
            ids=tuple(i for i,b in enumerate(bits) if b)
            expected=sum(prod(eps if b else 1-eps for b in d)*raw(d,ids) for d in product((0,1),repeat=3))
            assert raw([eps]*3,ids)==expected; checks+=1
        # total cumulance conditioning on x0: all partitions, signed normalized law
        def weight(x): return prod((1-eps)*p0[xj]+eps*tail[xj] for xj in x)*(2+seed+(x[0]+x[1])**2+x[1]*x[2]+2)
        z=sum(map(weight,states)); masses={a:sum(weight(x) for x in states if x[0]==a) for a in (-1,0,1)}
        def moment(ids,a=None):
            return sum(weight(x)*prod(mark(x,i) for i in ids) for x in states if a is None or x[0]==a)/(z if a is None else masses[a])
        for k in range(1,5):
            lhs=cumulant(moment,tuple(range(k)))
            rhs=F(0)
            for p in parts(list(range(k))):
                def outer(ids): return sum(masses[a]/z*prod(cumulant(lambda js:moment(js,a),p[i]) for i in ids) for a in masses)
                rhs+=cumulant(outer,tuple(range(len(p))))
            assert lhs==rhs; checks+=1
# Gaussian quadratic composite: centered X^2-1, E X^(2k)=(2k-1)!!
m={k:s.expand((s.Symbol('x')**2-1)**k) for k in range(1,5)}
x=s.Symbol('x'); moments={k:sum(c*s.factorial2(e[0]-1) if e[0] else c for e,c in s.Poly(v,x).terms()) for k,v in m.items()}
assert moments=={1:0,2:2,3:8,4:60}; checks+=1
assert moments[4]-3*moments[2]**2==48; checks+=1
print(f'{checks} exact assertions PASS; Gaussian composite moments {moments}')
