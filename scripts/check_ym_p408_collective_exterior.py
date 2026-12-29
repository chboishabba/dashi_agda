#!/usr/bin/env python3
"""Exact SU2 exterior-edge saddle and paired response on the original D4 star.
Bounded selected charts only; not Wilson exterior integration or physical decay.
"""
from fractions import Fraction as Q
from itertools import combinations, product
import sympy as S
from math import comb

E = [(i,j) for i,j in combinations(range(8),2) if i//2 != j//2]
B = S.zeros(24,8)
for k,(i,j) in enumerate(E): B[k,i],B[k,j] = 1,-1
R = B[:,1:]; H = R.T*R; Li = H.inv(); Y = -Li*R.T
Y = [[Q(v) for v in row] for row in Y.tolist()]
Li = [[Q(v) for v in row] for row in Li.tolist()]
zero = (Q(0),)*3
axes = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(k,a): return tuple(k*x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def mul(M,A): return [tuple(sum(k*v[j] for k,v in zip(row,A)) for j in range(3)) for row in M]
def qmul(a,b):
    s,u=a; t,v=b
    return s*t-dot(u,v),add(add(scale(s,v),scale(t,u)),cross(u,v))
def exp4(u):
    n=dot(u,u)
    return [(Q(1),zero),(Q(0),u),(-n/2,zero),(Q(0),scale(-n/6,u)),(n*n/24,zero)]
def series_mul(a,b):
    out=[]
    for k in range(5):
        p=[qmul(a[i],b[k-i]) for i in range(k+1)]
        out.append((sum(v[0] for v in p),tuple(sum(v[1][j] for v in p) for j in range(3))))
    return out

edge_checks=0
def saddle(z,h,verify=False):
    global edge_checks
    # All logs in units t/sqrt(3). The exterior edge is the SAME in all copies.
    A=[zero]*24
    for i,v in enumerate(range(2,6)): A[E.index((0,v))]=scale(Q(z[i]),axes[i])
    A[E.index((2,4))]=(Q(h),Q(0),Q(0))
    y=[zero]+mul(Y,A); grad=[zero]*8; cubic=quartic=energy=Q(0)
    for k,(i,j) in enumerate(E):
        u,v,w=y[i],A[k],scale(-1,y[j]); a,b,c=map(lambda v:dot(v,v),(u,v,w))
        uv,uw,vw=dot(u,v),dot(u,w),dot(v,w)
        f3=dot(cross(u,v),w)
        q4=(a*a+b*b+c*c)/24+(a*b+a*c+b*c)/4+uv*((a+b)/6+c/2)+uw*((a+c)/6+b/2)+vw*((b+c)/6+a/2)
        energy+=dot(add(add(u,v),w),add(add(u,v),w))/2
        cubic+=f3; quartic+=q4
        grad[i]=add(grad[i],scale(-1,cross(v,y[j])))
        grad[j]=add(grad[j],scale(-1,cross(y[i],v)))
        if verify:
            p=series_mul(series_mul(exp4(u),exp4(v)),exp4(w))
            assert p[2][0]==-dot(add(add(u,v),w),add(add(u,v),w))/2
            assert p[3][0]==-f3 and p[4][0]==q4
            edge_checks+=3
    shift=mul(Li,grad[1:]); relax=sum(dot(a,b) for a,b in zip(grad[1:],shift))/2
    return energy,cubic,quartic+relax

r,s,x=S.symbols('r s x'); p=(1,-1,0)
Z=[0,0]; F=[0,0]; V=[0,0]; K=[0,0]; K0=[0,0]; checks=0
for a,b,c in product(range(3),repeat=3):
    g=(0,a,b,c); nr=int(a==0)+int(b==c); ns=sum(i==j for i in g[:2] for j in g[2:]); j=int((b+c-a)%3!=0); w=r**nr*s**ns
    rows=[tuple(p[(rr+i)%3] for i in g) for rr in range(3)]
    q={h:tuple(sum(v) for v in zip(*(saddle(z,h,verify=(g==(0,0,1,2))) for z in rows))) for h in (-2,-1,0,1,2)}
    assert q[1][0]-q[0][0]==q[-1][0]-q[0][0]==q[2][0]/4-q[0][0]/4; checks+=1
    assert q[0][1]==0 and q[1][1]==-q[-1][1] and q[2][1]==2*q[1][1] and q[-2][1]==-2*q[1][1]; checks+=1
    # The h^4 coefficient is independent of phase; remove it using the pure exterior.
    pure=saddle((0,0,0,0),1)[2]*3
    even=(q[1][2]+q[-1][2])/2-q[0][2]-pure
    assert (q[2][2]+q[-2][2])/2-q[0][2]-16*pure==4*even; checks+=1
    Z[j]+=w; F[j]+=w*q[1][1]; V[j]+=w*q[1][1]**2; K[j]+=w*even; K0[j]+=w*q[0][2]

def D(col): return S.factor(col[0]*Z[1]-col[1]*Z[0])
assert S.expand(F[0]+(r*r*s**4-2*r+s*s)/9)==0
assert S.expand(F[1]-(r*r-2*r*s*s+s)/9)==0; checks+=2
for label,col in [('cubic',F),('cubic square',V),('mixed relaxed quartic',K),('base quartic',K0)]:
    print(label, 'columns', [S.factor(v) for v in col], 'D',D(col))
    print('D(x)', S.factor(D(col).subs({r:x**6,s:x**7})))
dx=lambda col: S.factor(D(col).subs({r:x**6,s:x**7}))
for label,poly in [('odd cubic',dx(F)/(x**13*(1-x))),('cubic square',-dx(V)/x**13),('paired full correction',-(dx(K)+8*(1-x)*dx(V))/(x**13*(1-x)))]:
    poly=S.Poly(S.cancel(poly),x); n=poly.degree()
    bern=[sum(poly.nth(i)*S.Rational(comb(j,i),comb(n,i)) for i in range(j+1)) for j in range(n+1)]
    assert all(v>0 for v in bern); checks+=len(bern)
    print(label, 'Bernstein',len(bern),'min',min(bern))
assert S.expand(K0[0]-(522044*r*r*s**4+1600831*r+2089239*s*s)/331776)==0
assert S.expand(K0[1]-(964116*r*r+4136854*r*s*s+3362669*s)/331776)==0; checks+=2
print('PASS',checks+edge_checks,'exact assertions')
