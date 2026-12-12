"""Exact finite three-translation controls; not a Wilson mass-gap test."""
from itertools import permutations, product
from fractions import Fraction as Q
import sympy as s

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

# Polynomial left elimination, independent of any orbit multiplicity.
a,b,c,x,y,z = s.symbols('a b c x y z')
m0 = x+y+z
m1 = a*x+b*y+c*z
m2 = a*a*x+b*b*y+c*c*z
check(s.expand(m2-(b+c)*m1+b*c*m0-(a-b)*(a-c)*x)==0)
V = s.Matrix([[1,1,1],[a,b,c],[a*a,b*b,c*c]])
check(s.expand(V.det()-(b-a)*(c-a)*(c-b))==0)
# Exact rational scalar controls, including repeated nodes and two probes.
for nodes in product(range(-2,3), repeat=3):
    a,b,c = map(Q,nodes)
    for x,y,z in product((-2,0,3), repeat=3):
        m0=x+y+z; m1=a*x+b*y+c*z; m2=a*a*x+b*b*y+c*c*z
        check(m2-(b+c)*m1+b*c*m0==(a-b)*(a-c)*x)
        if len(set(nodes))==3:
            check((m2-(b+c)*m1+b*c*m0)/((a-b)*(a-c))==x)
    if len(set(nodes))==3:
        x,y,z=b-c,c-a,a-b
        check(x+y+z==0 and a*x+b*y+c*z==0 and x!=0)
        check(a*a*x+b*b*y+c*c*z!=0)
# Exact unit-circle nodes and two-dimensional multiplicity spaces.
I=s.I
nodes=[s.Integer(1),-s.Integer(1),I,-I,(3+4*I)/5,(5+12*I)/13]
for a,b,c in permutations(nodes,3):
    V=s.Matrix([[1,1,1],[a,b,c],[a*a,b*b,c*c]])
    for k in range(3):
        e=s.eye(3)[:,k]
        r=s.expand(V.det())
        check(r!=0)
        check(all(s.expand(q)==0 for q in V.adjugate()*V*e-r*e))
# Near collision: no uniform inverse even with distinct unitary nodes.
for n in (2,4,8,16,32,64,128):
    t=Q(1,n)
    # a=1, b=(1-t^2+2it)/(1+t^2); |a-b|^2=4t^2/(1+t^2).
    real=(1-t*t)/(1+t*t); imag=2*t/(1+t*t)
    check(real*real+imag*imag==1)
    check((1-real)**2+imag**2==4*t*t/(1+t*t))
# Aliased orbit: identical phases cannot separate an antisymmetric pair.
check(s.Matrix([[1,1,1],[1,1,-1],[1,1,1]])*s.Matrix([1,-1,0])==s.zeros(3,1))
print(f'{checks} exact assertions PASS (elimination, distinct phases, two-probe obstruction, near collision, aliasing)')
