#!/usr/bin/env python3
"""Exact symbolic core/exterior formula checks, not continuum certification."""
import sympy as s
x=s.Matrix(s.symbols('x y z', real=True)); q=1+x.dot(x)
I=s.eye(3); polys=[(0,s.Integer(1)),(1,x[0]),(2,x[0]*x[1]),(2,x[0]**2-x[1]**2)]
def grad(f): return s.Matrix([s.diff(f,z) for z in x])
def lap(f): return sum(s.diff(f,z,2) for z in x)
def zero(v): return all(s.simplify(z)==0 for z in v)
count=0
for d,P in polys:
    for tail in (False,True):
        if tail and d==0: continue
        a=s.Rational(d,2)+(0 if tail else 1); f=q**(-a); fp=-a*f/q; fpp=-(a+1)*fp/q; fppp=-(a+2)*fpp/q
        G=grad(P); H=G.jacobian(x); g=f*G+2*P*fp*x
        h=f*H+2*fp*(G*x.T+x*G.T+P*I)+4*P*fpp*x*x.T
        lg=((4*d+6)*fp+4*(q-1)*fpp)*G+P*((8*d+20)*fpp+8*(q-1)*fppp)*x
        b=(d-2*a)*f+2*a*f/q; bp=(d-2*a)*fp+2*a*(fp/q-f/q**2)
        W=g.cross(I[:,2]); D=(b*G+2*P*bp*x).cross(I[:,2]);
        assert zero(g-grad(P*f)); count+=1
        assert zero(h-g.jacobian(x)); count+=1
        assert zero(lg-grad(lap(P*f))); count+=1
        assert s.simplify(sum(s.diff(W[j],x[j]) for j in range(3)))==0; count+=1
        assert zero(D-W-W.jacobian(x)*x); count+=1
        assert zero(lg.cross(I[:,2])-W.applyfunc(lap)); count+=1
print(f'{count} exact symbolic checks passed')
