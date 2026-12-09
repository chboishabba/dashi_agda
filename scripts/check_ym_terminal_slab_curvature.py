#!/usr/bin/env python3
"""Exact terminal transfer and separated curvature comparators; not continuum YM."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod
import sympy as S

G=(-4,-3,-2,-1,1,2,3,4)
TABLE=((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1))
def mul(a,b): return (1 if a*b>0 else -1)*TABLE[abs(a)-1][abs(b)-1]
def inv(a): return a if abs(a)==1 else -a
def word(*xs):
    z=1
    for x in xs: z=mul(z,x)
    return z
def w(x): return 16 if x==1 else 1 if x==-1 else 4
def conv(a,b): return {x:sum(a[y]*b[mul(inv(y),x)] for y in G) for x in G}
def slab():
    # Single spatial four-edge cycle, three links tree-fixed on each slice.
    # Q8 finite Haar comparator, integer temporal weights and half spatial weights.
    a={x:w(x) for x in G}; a4=conv(conv(a,a),conv(a,a))
    s={x:4 if x==1 else 1 if x==-1 else 2 for x in G}
    K=S.zeros(8); count=0
    for i,x in enumerate(G):
        for j,y in enumerate(G):
            direct=sum(w(word(b,inv(a)))*w(word(c,inv(b)))*w(word(d,inv(c)))*w(word(x,a,inv(y),inv(d)))
                       for a,b,c,d in product(G,repeat=4))
            reduced=sum(a4[word(x,a,inv(y),inv(a))] for a in G)
            assert direct==reduced;count+=1
            K[i,j]=s[x]*s[y]*direct
    assert K==K.T and min(K)>0;count+=2
    # All principal minors: exact PSD, including gauge-projected null space.
    for size in range(1,9):
        for ids in combinations(range(8),size):
            assert K.extract(ids,ids).det()>=0;count+=1
    assert K.rank()==5;count+=1
    print('Q8 actual cycle slab: rank',K.rank(),'checks',count,flush=True)
    return count

def tensor_transfer():
    # Product of independent two-state reversible positive transfer kernels.
    q=Q(1,2); checks=0
    for n in range(1,9):
        # Exact spectrum by character basis: q^|S|.
        vals=[q**sum(bits) for bits in product((0,1),repeat=n)]
        assert max(vals[1:])==q; checks+=1
        # Global opposite boundary ratio grows exponentially with n.
        assert ((1+q)/(1-q))**(2*n)==9**n;checks+=1
        for m in range(2,8):
            tail=sum(v**m for v in vals[1:])
            assert tail==(1+q**m)**n-1;checks+=1
            assert tail<=q**(m-2)*sum(v*v for v in vals);checks+=1
        # Actual Walsh-character periodic trace expectation.
        for r in range(1,5):
            m=r+3
            parity=[sum(bits[:1]) for bits in product((0,1),repeat=n)]
            got=sum(vals[i]**(m-r)*vals[i^(1<<(n-1))]**r for i in range(2**n))/sum(v**m for v in vals)
            assert got==(q**r+q**(m-r))/(1+q**m);checks+=1
            assert abs(got-q**r)<=2*sum(v**(m-r) for v in vals[1:]);checks+=1
    print('product transfer volume/clock and trace-tail checks',checks,flush=True)
    return checks

def curvature():
    # pi^2 times the free F12 covariance; pi^4 times its squared Wick term.
    # Coordinate order (time,x1,x2,x3). Supports are boxes, each centered
    # on opposite sides of the reflection plane at +/- t/2, radius t/16.
    count=0
    x=S.symbols('x0:4', real=True); r2=sum(z*z for z in x)
    actual=S.simplify(-(S.diff(1/(4*r2),x[1],2)+S.diff(1/(4*r2),x[2],2)))
    assert S.simplify(actual-(1/r2**2-2*(x[1]**2+x[2]**2)/r2**3))==0;count+=1
    for t in (Q(1),Q(1,2),Q(1,4),Q(1,8)):
        for d in product((-1,0,1),repeat=4):
            p=(t+t*d[0]/8,)+tuple(t*k/8 for k in d[1:])
            r=sum(z*z for z in p); h=p[1]**2+p[2]**2
            c=(r-2*h)/r**3
            assert c>=Q(1,4)/t**4;count+=1
            for dim in (3,8,14,248):
                assert 2*dim*c*c>=Q(dim,8)/t**8;count+=1
    print('separated curvature comparator checks',count,flush=True)
    return count

def main():
    total=slab()+tensor_transfer()+curvature()
    print('PASS',total,'exact counted checks; finite comparator, not physical cutoff-uniform gap',flush=True)
if __name__=='__main__':main()
