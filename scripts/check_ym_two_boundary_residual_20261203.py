"""Exact nested-score, covariance and residual contraction controls."""
from fractions import Fraction as F
from itertools import product
import sympy as S

def cond(w,f,labels):
    z={k:sum(w[i] for i,l in enumerate(labels) if l==k) for k in set(labels)}
    return [sum(w[j]*f[j] for j,l in enumerate(labels) if l==k)/z[k] for k in labels]
def dot(w,f,g): return sum(a*b*c for a,b,c in zip(w,f,g))
def diff(f,g): return [a-b for a,b in zip(f,g)]
def mean(w,f): return dot(w,f,[1]*len(w))

def main():
    count=0; n=8; l1=[i//2 for i in range(n)]; l2=[i//4 for i in range(n)]
    for seed in range(16):
        w=[F(1+(i*i+seed*i)%11) for i in range(n)];z=sum(w);w=[a/z for a in w]
        for u,v in product(range(5),repeat=2):
            f=[F((i*(u+1)+i*i)%7-3) for i in range(n)]
            g=[F((i*(v+2)+i**3)%9-4) for i in range(n)]
            a,b=cond(w,f,l1),cond(w,g,l1); c,d=cond(w,a,l2),cond(w,b,l2)
            assert c==cond(w,f,l2) and d==cond(w,g,l2);count+=2
            assert dot(w,f,g)==dot(w,diff(f,a),diff(g,b))+dot(w,a,b);count+=1
            assert dot(w,a,b)==dot(w,diff(a,c),diff(b,d))+dot(w,c,d);count+=1
            # Negative Hessian of -log E exp(-t f-s g): -conditional covariance.
            # Formal coefficient: Z=1-t a-s b+ts E fg; -log Z has mixed coefficient ab-E fg.
            fg=[x*y for x,y in zip(f,g)]; m=cond(w,fg,l1)
            assert mean(w,[x*y-z for x,y,z in zip(a,b,m)])==-dot(w,diff(f,a),diff(g,b));count+=1
            assert dot(w,c,c)<=dot(w,a,a)<=dot(w,f,f);count+=1
        # Coarse-measurable centered scores survive identically: no strict generic contraction.
        f=[F(k) for k in l2];f=[x-mean(w,f) for x in f]
        assert cond(w,f,l1)==cond(w,f,l2)==f and dot(w,f,f)>0;count+=1
    # SU2 path change of two transported curvature factors: positive norm squares,
    # equal quadratic Taylor coefficients but different cubic ones.
    t=S.symbols('t',real=True);X=S.Matrix([[0,S.I],[S.I,0]]);Y=S.Matrix([[0,1],[-1,0]]);Z=S.diag(S.I,-S.I)
    # actual curvature deficits I-exp(tX), I-exp(tY); adjoint exp(tZ) changes Y by t[Z,Y].
    def exp3(A): return S.eye(2)+t*A+t*t*A*A/2+t**3*A**3/6
    x=S.eye(2)-exp3(X);y=S.eye(2)-exp3(Y); yp=exp3(Z)*y*exp3(-Z)
    def sq(a): return S.expand(S.trace(a.conjugate().T*a)/4)
    delta=S.Poly(sq(x+yp)-sq(x+y),t)
    assert delta.nth(0)==delta.nth(1)==delta.nth(2)==0;count+=3
    assert delta.nth(3)!=0;count+=1
    print('EXACT',count,'PASS; cubic reference difference',delta.nth(3),flush=True)
if __name__=='__main__': main()
