#!/usr/bin/env python3
"""Exact finite conditional bridge checks for CSK8 seam mean identities."""
from fractions import Fraction as F
from itertools import product

count = 0
def check(a,b):
    global count
    assert a == b, (a,b)
    count += 1

# Each seam has independent reflected halves, with positive unnormalized
# path weights. Scores include the shared endpoints with half weight.
seams = [[(F(1),F(-2)),(F(2),F(1))],
         [(F(3),F(0)),(F(1),F(4)),(F(2),F(-1))]]
total = sum(sum(w for w,a in paths)**2 for paths in seams)
def avg(paths, f):
    return sum(w*f(i,a) for i,(w,a) in enumerate(paths))/sum(w for w,a in paths)
pi = [sum(w for w,a in p)**2/total for p in seams]
g = [avg(p,lambda i,a:a) for p in seams]
v = [avg(p,lambda i,a:(a-g[j])**2) for j,p in enumerate(seams)]
mean = sum(p*x for p,x in zip(pi,g))
var = sum(p*(x-mean)**2 for p,x in zip(pi,g))
# Derivatives of log Z from the full two-half tilted partition.
z1 = z2 = F(0)
for paths in seams:
    for (w,a),(q,b) in product(paths,repeat=2):
        z1 += w*q*(a+b)/total
        z2 += w*q*(a+b)**2/total
check(z1,2*mean)
check(z2-z1*z1,4*var+2*sum(p*x for p,x in zip(pi,v)))

# Two signed marked channels with nonzero first/second jets.
# Check the normalized quotient using ordinary derivatives, with
# arbitrary fixed drift and nonconstant seam conditional means.
alpha = [F(1),F(-1)]
u = [[[(F((j+1)*(i+1)+c),F(i-c),F(1+c-i))
       for i in range(len(p))] for c in range(2)] for j,p in enumerate(seams)]
def dot(j,a,b):
    return sum(alpha[c]*a[c]*b[c] for c in range(2))
# Raw full quotient derivatives via independent path enumeration.
num = [F(0)]*3
for j,paths in enumerate(seams):
    for i,(w,a) in enumerate(paths):
        for k,(q,b) in enumerate(paths):
            for c in range(2):
                x,dx,ddx=u[j][c][i]; y,dy,ddy=u[j][c][k]
                t=alpha[c]*w*q/total
                num[0]+=t*x*y
                num[1]+=t*(dx*y+x*dy+(a+b)*x*y)
                num[2]+=t*(ddx*y+2*dx*dy+x*ddy+2*(a+b)*(dx*y+x*dy)+(a+b)**2*x*y)
d0=F(7,5)
rhs=F(0)
for j,paths in enumerate(seams):
    h=[]; k=[]; l=[]
    for c in range(2):
        h.append(avg(paths,lambda i,a:u[j][c][i][0]))
        k.append(avg(paths,lambda i,a:u[j][c][i][1]+(a-g[j])*u[j][c][i][0]))
        l.append(avg(paths,lambda i,a:u[j][c][i][2]+2*(a-g[j])*u[j][c][i][1]+((a-g[j])**2-v[j])*u[j][c][i][0]))
    m=g[j]-d0
    rhs+=pi[j]*(2*dot(j,k,k)+2*dot(j,l,h)+8*m*dot(j,k,h)+(4*m*m+2*v[j])*dot(j,h,h))
check(rhs,num[2]-4*d0*num[1]+4*d0*d0*num[0])
print(f"{count} exact seam checks PASS")
