"""Exact finite atomic-plus-density controls for the paired N-mu primitive.
Synthetic ordinate measure only. Does not evaluate the actual zeta zeros or prove RH.
"""
from fractions import Fraction as F
from math import factorial
from itertools import product
import sympy as sp

ATOMS = [(F(-7,2),2),(F(-1),1),(F(0),3),(F(1,2),2),(F(2),1),(F(7,2),2)]
MU=F(3,2)

def D(L,R):
    assert L<=R
    return sum(m for g,m in ATOMS if L<g<=R)-MU*(R-L)

def U(b,k,x):
    if x>=b:
        return sum(m*(x-g)**k/factorial(k) for g,m in ATOMS if b<g<=x)-MU*(x-b)**(k+1)/factorial(k+1)
    return (-1)**(k+1)*(sum(m*(g-x)**k/factorial(k) for g,m in ATOMS if x<g<=b)-MU*(b-x)**(k+1)/factorial(k+1))

def P(b,t,r,k,q):
    return r**(4-k)*(U(b,k,t+r*q)-(-1)**k*U(b,k,t-r*q))

# Rational interpolatory integration of degree <=4, using interior nodes.
# Independent of U(k+1); exact on each open polynomial piece, no atom endpoints sampled.
x=sp.symbols('x'); nodes=[F(i,6) for i in range(1,6)]
weights=[]
for i,a in enumerate(nodes):
    p=sp.prod((x-sp.Rational(b))/(sp.Rational(a)-sp.Rational(b)) for j,b in enumerate(nodes) if j!=i)
    weights.append(F(sp.integrate(sp.expand(p),(x,0,1))))
assert all(sum(w*a**k for w,a in zip(weights,nodes))==F(1,k+1) for k in range(5))

def integral(fun,a,b,breaks):
    if b<a: return -integral(fun,b,a,breaks)
    xs=sorted({a,b,*[z for z in breaks if a<z<b]})
    return sum((R-L)*sum(w*fun(L+(R-L)*v) for w,v in zip(weights,nodes)) for L,R in zip(xs,xs[1:]))

def check():
    grid=[F(i,2) for i in range(-8,9)]; bases=[F(-2),F(0),F(1,2),F(3)]
    cocycles=physical=paired=gauge=pin=0
    for b,L,R in product(bases,grid,grid):
        if L<=R:
            assert U(b,0,R)-U(b,0,L)==D(L,R);cocycles+=1
    for b,L,R,k in product(bases,grid[::2],grid[::2],range(4)):
        assert U(b,k+1,R)-U(b,k+1,L)==integral(lambda y:U(b,k,y),L,R,[b,*[g for g,m in ATOMS]])
        physical+=1
    qgrid=[F(-2),F(-1,2),F(0),F(1,2),F(1),F(2)]
    for b,t,r in product(bases,[F(1,2),F(2),F(3)], [F(1,2),F(1),F(3,2)]):
        br=[(g-t)/r for g in [b,*[z for z,m in ATOMS]]]+[(t-g)/r for g in [b,*[z for z,m in ATOMS]]]
        for a,Q,k in product(qgrid,qgrid,range(4)):
            assert P(b,t,r,k+1,Q)-P(b,t,r,k+1,a)==integral(lambda q:P(b,t,r,k,q),a,Q,br)
            paired+=1
        g=lambda k,q:P(b,t,r,k,q)-P(t,t,r,k,q)
        c1,c3=g(1,F(0)),g(3,F(0))
        for q in qgrid:
            assert g(0,q)==0
            assert g(1,q)==c1 and g(2,q)==c1*q
            assert g(3,q)==c3+c1*q*q/2 and g(4,q)==c3*q+c1*q**3/6
            gauge+=1
        for L in grid:
            assert P(b,t,r,4,(t-L)/r)==U(b,4,2*t-L)-U(b,4,L)
            pin+=1
    # Exact whole finite IBP on a polynomial wave fixture (not actual W).
    # Four signed endpoints, and their cancellation under a base change.
    q=sp.symbols('q'); c=1+2*q-q**2+q**4/7+q**6/11
    # Keep rational evaluation of each derivative polynomial.
    coeff=[sp.Poly(sp.diff(c,q,k),q) for k in range(1,6)]
    def C(k,q): return sum(F(v)*q**i for (i,),v in coeff[k-1].terms())
    # Higher-degree products require exact quadrature of degree 10.
    nodes11=[F(i,12) for i in range(1,12)]
    weights11=[]
    for i,a in enumerate(nodes11):
        p=sp.prod((q-sp.Rational(b))/(sp.Rational(a)-sp.Rational(b)) for j,b in enumerate(nodes11) if j!=i)
        weights11.append(F(sp.integrate(sp.expand(p),(q,0,1))))
    assert all(sum(w*a**k for w,a in zip(weights11,nodes11))==F(1,k+1) for k in range(11))
    def integ11(fun,a,b,breaks):
        xs=sorted({a,b,*[z for z in breaks if a<z<b]})
        return sum((R-L)*sum(w*fun(L+(R-L)*v) for w,v in zip(weights11,nodes11)) for L,R in zip(xs,xs[1:]))
    ibp=envelopes=0
    for b,t,r,a,Q in product(bases,[F(1,2),F(2)], [F(1,2),F(1)], [F(0),F(1,4)], [F(1),F(2)]):
        br=[(g-t)/r for g in [b,*[z for z,m in ATOMS]]]+[(t-g)/r for g in [b,*[z for z,m in ATOMS]]]
        B=lambda x:sum((-1)**i*C(i+1,x)*P(b,t,r,i+1,x) for i in range(4))
        outer=integ11(lambda q:C(1,q)*P(b,t,r,0,q),a,Q,br)
        inside=integ11(lambda q:C(5,q)*P(b,t,r,4,q),a,Q,br)
        assert outer==B(Q)-B(a)+inside;ibp+=1
        # A conservative exact cap on this synthetic discrepancy, including both endpoint conventions.
        M=r**4*(sum(m for g,m in ATOMS)+2*MU*r*Q)
        for k,j in product(range(5),range(9)):
            v=Q*j/8
            assert abs(P(t,t,r,k,v))<=M*v**k/factorial(k);envelopes+=1
    # Independent symbolic polynomial gauge check.
    c1,c3=sp.symbols('c1 c3'); J=[c1,c1*q,c3+c1*q*q/2,c3*q+c1*q**3/6]
    B=sum((-1)**i*sp.diff(c,q,i+1)*J[i] for i in range(4))
    assert sp.expand(sp.diff(B,q)+sp.diff(c,q,5)*J[3])==0
    print(f'PASS {cocycles} exact half-open cocycles; {physical} physical recurrences; {paired} paired recurrences; {gauge} complete two-jet gauges; {pin} fixed-left pins; {ibp} exact full signed IBP controls; {envelopes} finite primitive envelopes; exact signed boundary-gauge identity')
if __name__=='__main__':check()
