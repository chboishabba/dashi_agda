"""Exact finite controls for temporal-holonomy decrement cancellation.

Q8 gauge orbit and a Z2 Wilson time-ladder fixture; neither is a
continuous four-dimensional Wilson mass-gap computation.
"""
from itertools import product
from fractions import Fraction as Q

ONE = (1, 0, 0, 0)
G = [tuple(sign if j == k else 0 for j in range(4))
     for k in range(4) for sign in (-1, 1)]

def mul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,
            w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)

def inv(a):
    return (a[0],-a[1],-a[2],-a[3])

def hol(u):
    h=ONE
    for x in u: h=mul(h,x)
    return h

def gauge(u,g):
    return tuple(mul(mul(g[t],u[t]),inv(g[(t+1)%len(u)])) for t in range(len(u)))

q8=0
for u in product(G,repeat=3):
    g=(ONE,u[0],mul(u[0],u[1]))
    assert gauge(u,g)==(ONE,ONE,hol(u))
    for k in range(3):
        v=u[k:]+u[:k]
        h=hol(u[:k])
        assert hol(v)==mul(mul(inv(h),hol(u)),h)
        # Explicit periodic gauge mapping u to its cyclic translate.
        a=[inv(h)]
        for t in range(2): a.append(mul(mul(inv(v[t]),a[-1]),u[t]))
        assert gauge(u,a)==v
        q8+=1

# Two spatial vertices, one spatial link on each of three periodic time
# slices, six temporal links. Literal Z2 temporal plaquette word.
T=3
S=list(product((-1,1),repeat=T))
rows=[]
for l,r in product(S,repeat=2):
    z=0; num=[0]*T; marked=[]
    for s in S:
        p=tuple(s[t]*r[t]*s[(t+1)%T]*l[t] for t in range(T))
        w=2**sum(v==1 for v in p)
        z+=w
        for t in range(T): num[t]+=w*p[t]
        marked.append((s,p,w))
    means=tuple(Q(n,z) for n in num)
    assert len(set(means))==1
    h=(hol_z2:=l[0]*l[1]*l[2],r[0]*r[1]*r[2])
    rows.append((h,l,r,z,means,marked))
classes={}
for h,l,r,z,m,marked in rows:
    assert classes.setdefault(h,m)==m
assert len(set(classes.values()))>1
Z=sum(row[3] for row in rows)
# Signed translation difference; exact cancellation of the entire
# conditional-mean part even though that part has nonzero covariance.
full=Q(0); residual=Q(0); outer=Q(0); cov_outer=Q(0); mean=Q(0)
for h,l,r,z,m,marked in rows:
    for s,p,w in marked:
        full+=Q(w,Z)*p[0]*(p[0]-p[1])
        residual+=Q(w,Z)*(p[0]-m[0])*((p[0]-m[0])-(p[1]-m[1]))
    outer+=Q(z,Z)*m[0]*(m[0]-m[1])
    cov_outer+=Q(z,Z)*m[0]*m[1]
    mean+=Q(z,Z)*m[0]
assert outer==0 and full==residual and full>0 and cov_outer-mean**2>0
print(f'{q8} exact Q8 periodic gauge/translation checks; {len(rows)} Z2 temporal exteriors; {len(rows)*len(S)} full histories PASS')
print(f'holonomy means={classes}; exterior covariance={cov_outer-mean**2}; exterior decrement={outer}; full=residual={full}')
