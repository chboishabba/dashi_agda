"""TG90. Exact signed split on an interacting ring and spectral controls."""
from itertools import product
from fractions import Fraction as R
from collections import defaultdict
import sympy as sp

count=0
def check(test):
    global count
    assert test
    count+=1

# Interior 0,1. Collar 5,2. Exterior beyond it 3,4.
states=list(product((-1,1),repeat=6))
for k in (1,2,4):
    w={x:R(k**sum(x[i]==x[i-1] for i in range(6))) for x in states}
    def avg(f):
        return sum(w[x]*f[x] for x in states)/sum(w.values())
    def cond(f,J):
        a,b=defaultdict(R),defaultdict(R)
        def key(x): return tuple(x[i] for i in J)
        for x in states:
            a[key(x)]+=w[x]*f[x]
            b[key(x)]+=w[x]
        return {x:a[key(x)]/b[key(x)] for x in states}
    def inner(f,g): return avg({x:f[x]*g[x] for x in states})
    def sub(f,g): return {x:f[x]-g[x] for x in states}
    def mul(f,g): return {x:f[x]*g[x] for x in states}
    B=(0,3,4)
    collar=(2,5)
    tube=(0,1,2,5)
    i={x:R(x[0]*x[1]+2*x[1]*x[2]) for x in states}
    o={x:R(x[2]*x[3]+3*x[3]*x[4]+x[4]*x[5]) for x in states}
    s={x:i[x]+o[x] for x in states}
    so=cond(o,collar)
    check(cond(o,tube)==so)
    sb=cond(s,B)
    for t in range(1,10):
        F=[{x:R(x[1]+t*x[0]*x[1]) for x in states},
           {x:R(t*x[0]+x[1]*x[2]) for x in states}]
        X=[cond(f,B) for f in F]
        E,D=[inner(f,f) for f in X]
        r=E/(E+D)
        total=direct=R(0)
        for f,xv,c in zip(F,X,(1-r,-r)):
            z={x:c*xv[x] for x in states}
            # RS1 with fixed raw marks.
            direct+=inner(z,sub(mul(xv,sb),cond(mul(f,s),B)))-inner(z,mul(xv,sub(sb,{x:avg(s) for x in states})))
            y={x:-f[x]*(i[x]+so[x]-avg(s)) for x in states}
            l=mul(f,sub(o,so))
            check(all(v==0 for v in cond(l,tube).values()))
            check(inner(l,l)==inner(cond(mul(f,f),collar),cond(mul(sub(o,so),sub(o,so)),collar)))
            zs,zt=cond(z,collar),cond(z,tube)
            ys=cond(y,collar)
            total+=inner(zs,ys)+inner(sub(zt,zs),sub(y,ys))-inner(sub(z,zt),l)
            check(inner(z,z)==inner(zs,zs)+inner(sub(zt,zs),sub(zt,zs))+inner(sub(z,zt),sub(z,zt)))
        check(total==direct)
print('signed split checkpoint',count,flush=True)

p,a=sp.symbols('p a',positive=True)
check(sp.simplify(sp.integrate(1/(1+(p/a)**2),(p,0,sp.oo))/(2*sp.pi**2)-a/(4*sp.pi))==0)
# Haar affinity on discrete torus. A delta has uniform spectral mass.
# Weighted Cauchy at zero requires regularisation or a removed atom.
for n in range(3,17):
    grid=[sum(j*j for j in v) for v in product(range(-(n//2),n-n//2),repeat=3)]
    for b in (1,2,4,8):
        amp=[0 if not q else (b+q)%7 for q in grid]
        h=[q*(b*b+q) for q in grid]
        check(sum(amp)**2<=sum(x*x*y for x,y in zip(amp,h))*sum(R(1,y) for y in h if y))
        check(sum(amp)**2<=len(grid)*sum(x*x for x in amp))
        check(sum(1 for q in grid if q==0)==1)
# M4/M2 under a gapless discrete tilt, and signed response weights.
for n in range(2,41):
    y=[R(i,i+1) for i in range(1,n+1)]
    d=[v**n*(1-v)**2 for v in y]
    u=[w*(1-v)**2/v for w,v in zip(d,y)]
    r=sum(u)/(sum(u)+sum(d))
    z=[(1-r)**2*x+r*r*w for x,w in zip(u,d)]
    check(sum(z)==(sum(u)+sum(d))*r*(1-r))
    def ratio(j):
        return sum(x*(1-v)**4*v**j for x,v in zip(z,y))/sum(x*(1-v)**2*v**j for x,v in zip(z,y))
    check(ratio(1)<=ratio(0))
print('TG90 checkpoint',count)

# Two independent completions given the collar. Neither half is reweighted.
for k in (1,2,5):
    w={x:R(k**sum(x[i]==x[i-1] for i in range(6))) for x in states}
    so=cond(o,collar)
    # Hide endpoint 4 to force a nontrivial invisible exterior score.
    h=cond(o,(2,3,5))
    for j in range(1,8):
        f={x:R(x[0]+j*x[1]) for x in states}
        c=cond(f,(0,2,5))
        z=cond(f,(0,3))
        zs=cond(z,collar)
        fs=cond(f,collar)
        vis=sub(h,so)
        check(inner(z,mul(f,sub(o,so)))==inner(z,mul(c,vis)))
        check(inner(vis,vis)<inner(sub(o,so),sub(o,so)))
        check(inner(zs,mul(fs,so))+inner(z,mul(c,vis))==
              inner(z,mul(c,h))-inner(sub(cond(z,(0,2,5)),zs),mul(c,so)))
        pairs=[(x,y,w[x]*w[y]) for x in states for y in states if x[2]==y[2] and x[5]==y[5]]
        den={x:sum(w[y] for y in states if y[2]==x[2] and y[5]==x[5]) for x in states}
        cross=sum(v*(c[x]-c[y])*(h[x]-h[y])*(z[x]-z[(x[0],x[1],x[2],y[3],y[4],x[5])]-z[(y[0],y[1],x[2],x[3],x[4],x[5])]+z[y])/den[x] for x,y,v in pairs)/(4*sum(w.values()))
        check(cross==inner(z,mul(sub(c,fs),vis)))
print('including visible score and rectangular differences PASS',count)
