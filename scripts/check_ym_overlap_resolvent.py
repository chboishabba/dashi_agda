#!/usr/bin/env python3
"""GB9: exact finite resolvent and rooted SU2 invariant controls; no physical gap claim."""
from fractions import Fraction as F
from itertools import product, combinations
N=0
def ck(v):
    global N
    assert v
    N+=1
# The actual commuting left/right spectral coordinates, arbitrary paired weights.
for l,r,eta,scale in product((F(1,8),F(1,2),F(1)),(F(1,16),F(1,4),F(7,8)),(F(1,100),F(1),F(10)),(F(1,10),F(1),F(10))):
    a=l-r; s=l+r; q=a*a/(s*s); z=a/(s*s+eta)
    n=a*z; cost=s*s*z*z
    ck(0<=cost<=n<=q)
    ck(q-n==q*eta/(s*s+eta))
    ck(n-cost==eta*z*z)
    ck((scale*a)**2/((scale*s)**2+scale**2*eta)==n)
    ck(q==0 or n*n/cost==q)
    E=(l-r)**2/(l*r)
    ck(E>=4*n/(1-n))
# GB6 two-pair negative-control data, now use positive resolvent.
a=(F(1,8),F(3,4)); s=(F(15,8),F(5,4)); x=(F(3),F(1)); D=sum(v*v for v in x)
q=sum((ai/si*xi)**2 for ai,si,xi in zip(a,s,x))/D
for eta in (F(1,100),F(1,10),F(1),F(10)):
    z=[ai*xi/(si*si+eta) for ai,si,xi in zip(a,s,x)]
    n=sum(ai*xi*zi for ai,xi,zi in zip(a,x,z)); cost=sum((si*zi)**2 for si,zi in zip(s,z))
    ck(0<cost<=n<=D*q); ck(n*n<=D*q*cost)
    ck(n-cost==eta*sum(zi*zi for zi in z))
    print('eta',eta,'N/D',float(n/D),'quotient squared',float(n*n/(D*cost)))
print('GB6 q',q,float(q))
# Rooted SU2 quaternions: single/pair/triple traces identify the oriented Gram.
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def cross(u,v):return (u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
def mul(p,q):
    a,u=p[0],p[1:];b,v=q[0],q[1:];w=cross(u,v)
    return (a*b-dot(u,v),*(a*vi+b*ui+wi for ui,vi,wi in zip(u,v,w)))
qs=[tuple(F(int(i==j)) for i in range(4)) for j in range(4)]+[(F(1,2),F(1,2),F(1,2),F(1,2)),(F(1,2),F(-1,2),F(1,2),F(-1,2))]
for p,q,r in product(qs,repeat=3):
    a,b,c=p[0],q[0],r[0]; u,v,w=p[1:],q[1:],r[1:]
    ck(mul(p,q)[0]==a*b-dot(u,v))
    ck(mul(mul(p,q),r)[0]==a*b*c-c*dot(u,v)-a*dot(v,w)-b*dot(u,w)-dot(cross(u,v),w))
    ck(mul(mul(p,q),r)[0]-mul(mul(p,r),q)[0]==-2*dot(cross(u,v),w))
print(N,'exact rational assertions PASS')
