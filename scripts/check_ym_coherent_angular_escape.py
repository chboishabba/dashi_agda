"""PM25-27 exact algebra and finite orbit controls; not continuous Wilson sampling."""
from fractions import Fraction as F
from itertools import product
import sympy as S

checks = 0
def ck(ok):
    global checks
    assert ok
    checks += 1

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sc(c,a): return tuple(c*x for x in a)
def conj(a): return (a[0],-a[1],-a[2],-a[3])
def mul(a,b):
    x,y,z,w=a; p,q,r,t=b
    return (x*p-y*q-z*r-w*t,x*q+y*p+z*t-w*r,
            x*r-y*t+z*p+w*q,x*t+y*r-z*q+w*p)
def conn(a,b,q): return mul(mul(a,q),conj(b))
def rot(q,h,v,c,s):
    p=add(sc(dot(q,h),h),sc(dot(q,v),v))
    j=add(sc(dot(q,h),v),sc(-dot(q,v),h))
    r=add(q,sc(-1,p))
    return add(r,add(sc(c,p),sc(s,j)))

axes=[tuple(F(i==j) for i in range(4)) for j in range(4)]
Q8=axes+[sc(-1,q) for q in axes]
R=[(F(3,5),F(4,5),F(0),F(0)),(F(1,3),F(2,3),F(2,3),F(0))]+Q8
R[1]=(F(1,3),F(2,3),F(2,3),F(0))
# Original plaquette identity with literal two parallel links and two transverse links.
for q,r,a,b in product(R,repeat=4):
    ck(mul(mul(mul(q,b),conj(r)),conj(a))[0]==dot(q,conn(a,b,r)))

# Complete two-site orbit expansion, arbitrary frozen SO(4) connection.
for idx in range(30):
    q=R[idx%len(R)]; r=R[(idx*3+1)%len(R)]
    a=R[(idx*5+2)%len(R)]; b=R[(idx*7+3)%len(R)]
    h=axes[idx%3]; h2=axes[(idx+1)%3]; v=axes[3]
    def split(x,h):
        p=add(sc(dot(x,h),h),sc(dot(x,v),v))
        j=add(sc(dot(x,h),v),sc(-dot(x,v),h))
        return add(x,sc(-1,p)),p,j
    u,p,j=split(q,h); w,z,k=split(r,h2)
    B=dot(p,conn(a,b,z)); C=dot(j,conn(a,b,k))
    D=dot(p,conn(a,b,k))+dot(j,conn(a,b,z))
    L=dot(p,conn(a,b,w))+dot(u,conn(a,b,z))
    M=dot(j,conn(a,b,w))+dot(u,conn(a,b,k))
    for c,s in [(F(3,5),F(4,5)),(F(3,5),-F(4,5)),(0,1),(0,-1),(-1,0),(1,0)]:
        x=rot(q,h,v,c,s); y=rot(r,h2,v,c,s)
        ck(dot(x,x)==dot(q,q) and dot(y,y)==dot(r,r))
        ck(dot(x,conn(a,b,y))-dot(q,conn(a,b,r))==(c-1)*L+s*M+s*s*(C-B)+s*c*D)
        # Equivariance under a residual pair of root gauges.
        g=R[(idx+2)%len(R)]; z0=R[(idx+4)%len(R)]
        ck(rot(conn(g,z0,q),conn(g,z0,h),conn(g,z0,v),c,s)==conn(g,z0,x))

# Exact four-site signed-coordinate orbit with arbitrary quaternion connections.
# These are finite uniform permutations, not SU(2) equilibrium integration.
hs=[axes[0],axes[1],sc(-1,axes[0]),sc(-1,axes[1])]; v=axes[2]
angles=[(1,0),(0,1),(-1,0),(0,-1)]
for seed in range(3):
    edges=[(Q8[(t+seed)%8],Q8[(2*t+seed+1)%8],1+(t+seed)%2) for t in range(4)]
    def score(q):
        return int(sum(w*dot(q[t],conn(a,b,q[(t+1)%4])) for t,(a,b,w) in enumerate(edges)))
    cap=sum(w for a,b,w in edges); Z=0; total=[0]*4; tails=[0]*9
    for q in product(Q8,repeat=4):
        A=score(q); weight=2**(A+cap); Z+=weight
        gains=[]
        for i,(c,s) in enumerate(angles):
            q1=tuple(rot(x,h,v,c,s) for x,h in zip(q,hs))
            ck(all(x in Q8 for x in q1))
            B=score(q1); gains.append(B-A); total[i]+=2**(B+cap)
        for t in range(9):
            if max(gains)>=t: tails[t]+=weight
    ck(all(z==Z for z in total))
    for t,w in enumerate(tails): ck(w*2**t<=4*Z)

# Original coherent static helix: one transverse circle, the other two
# directions (including time) constant. Quarter-turn removes its action loss.
for L in (3,4,6,8,12):
    for t in range(L):
        k=2*S.pi/L
        h=(S.cos(k*t),S.sin(k*t),0,0)
        h1=(S.cos(k*(t+1)),S.sin(k*(t+1)),0,0)
        v=(0,0,1,0)
        ck(all(S.simplify(x-y)==0 for x,y in zip(rot(h,h,v,0,1),v)))
        ck(S.simplify(dot(h,h1)-S.cos(k))==0)
        ck(1-S.cos(k)>0)
print(f'{checks} exact assertions PASS')
