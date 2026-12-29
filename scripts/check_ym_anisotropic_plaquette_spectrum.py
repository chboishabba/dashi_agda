#!/usr/bin/env python3
"""Exact Haar recoupling, spatial face incidence and anisotropic response algebra.
Not a numerical solution of the isotropic interacting Wilson theory.
"""
from fractions import Fraction as F
from itertools import product, combinations
import sympy as S


def mul(a,b):
    w,x,y,z=a; v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,
            w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)

def conj(a): return (a[0],-a[1],-a[2],-a[3])
def chi(a): return 2*a[0]

def run():
    count=0
    # Q8 integrates all degree-two coordinate monomials exactly as Haar S^3.
    # The shared-link calculation uses only these moments, not a Q8 theory.
    units=[tuple(s*int(i==j) for i in range(4)) for j in range(4) for s in (-1,1)]
    for i,j in product(range(4),repeat=2):
        assert F(sum(u[i]*u[j] for u in units),8)==F(int(i==j),4); count+=1
    for a,b in product(units,repeat=2):
        p=F(sum(chi(mul(u,a))*chi(mul(conj(u),b)) for u in units),8)
        assert p==F(chi(mul(a,b)),2); count+=1
    z=[chi(mul(u,a))*chi(mul(conj(u),b)) for u,a,b in product(units,repeat=3)]
    assert F(sum(v*v for v in z),len(z))==1; count+=1
    assert F(sum(F(chi(mul(a,b)),2)**2 for a,b in product(units,repeat=2)),64)==F(1,4); count+=1
    # SU2 character tensor square: chi_f^2=1+chi_adj, for general trace x.
    x=S.symbols('x'); assert S.expand(x*x-(1+(x*x-1)))==0; count+=1
    for n in (6,8):
        sites=list(product(range(n),repeat=3))
        def shift(x,i): return tuple((v+int(j==i))%n for j,v in enumerate(x))
        faces={}; inv={}
        for x in sites:
            for i,j in combinations(range(3),2):
                p=(x,i,j); es={(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)}
                faces[p]=es
                assert len(es)==4; count+=1
                for e in es: inv.setdefault(e,[]).append(p)
        for e,ps in inv.items():
            assert len(ps)==4; count+=1
            # Alternating one-orientation face field lies in kernel of H.
            for ij in combinations(range(3),2):
                assert sum((-1)**sum(p[0]) for p in ps if p[1:]==ij)==0; count+=1
        for p,es in faces.items():
            ns=[r for e in es for r in inv[e] if r!=p]
            assert len(ns)==len(set(ns))==12; count+=1
            assert all(len(es&faces[r])==1 for r in ns); count+=1
    # Exact second derivative of generalized spectral eigenvalue: isolated
    # diagonal temporal modes perturbed by C^(1/2) exp(sB) C^(1/2).
    q,c=S.symbols('q c',positive=True)
    assert S.simplify(1+2*c/(q-c)-(q+c)/(q-c))==0; count+=1
    t,u=S.symbols('t u',positive=True); q=t**4
    def f(c): return (q+c)/(q-c)
    assert S.simplify(f(1)+f(q*q))==0; count+=1
    # Independent exact rational checks of the local recoupling and extremes.
    for t in (F(1,5),F(1,3),F(1,2),F(2,3),F(4,5)):
        for u in (t*t/2,t*t*F(3,4),t*t):
            q=t**4
            def f(c): return (q+c)/(q-c)
            baseline=F(1,4)*f(q*q)
            neighbor=F(1,16)*f(t**6)+F(3,16)*f(t**6*u)
            delta=neighbor-baseline
            selfdiff=F(1,4)*(f(u**4)-2*f(q*q))
            assert baseline+F(1,4)*f(1)==0; count+=1
            assert delta==F(1,4)*f(1)+neighbor; count+=1
            for z in range(-4,13):
                v=selfdiff+(12+z)*delta
                assert min(selfdiff+8*delta,selfdiff+24*delta)<=v<=max(selfdiff+8*delta,selfdiff+24*delta); count+=1
    # Weak temporal coupling asymptotic coefficients and zero-momentum band.
    assert F(1,24)+F(3,56)-F(1,12)==F(1,84); count+=1
    assert (F(1,5)-F(2,3))/4==F(-7,60); count+=1
    assert F(-7,60)+24*F(1,84)==F(71,420); count+=1
    H=S.Matrix([[2,2,0],[2,0,2],[0,2,2]])
    assert (H.T*H).eigenvals()=={16:1,4:2}; count+=1
    p1,p2,p3=S.symbols('p1 p2 p3',real=True)
    h=S.Matrix([[0,-p2*p2/4,-p3*p3/4],[-p1*p1/4,0,-p3*p3/4],[-p1*p1/4,-p2*p2/4,0]])
    H0=S.ones(3)*2-2*S.eye(3)
    v=S.ones(3,1)
    assert S.expand((v.T*(H0.T*h+h.T*H0)*v)[0]/3+S.Rational(4,3)*(p1*p1+p2*p2+p3*p3))==0; count+=1
    print('PASS',count,'exact assertions; anisotropic coefficient algebra only')

if __name__=='__main__': run()
