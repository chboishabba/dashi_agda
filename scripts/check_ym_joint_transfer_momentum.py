"""Exact finite spectral controls for the charged transfer-momentum cut.
Not Wilson integration or a physical gap certificate.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

count = 0

def ck(v):
    global count
    assert v
    count += 1

# Real character of Z4^3, symmetrised in the transferred momentum.
def co(p, z):
    return (1, 0, -1, 0)[sum(x*y for x,y in zip(p,z)) % 4]

directions=[tuple(int(i==j) for j in range(3)) for i in range(3)]
transverse=[tuple(int(i==k)-int(j==k) for k in range(3)) for i,j in ((0,1),(1,2),(0,2))]

def symbol(p, ds):
    return sum(2-2*co(p,z) for z in ds)

def coeffs(m, ds):
    d={(0,0,0):1}
    for _ in range(m):
        g={}
        for z,w in d.items():
            g[z]=g.get(z,0)+6*w
            for v,h in product(ds,(-1,1)):
                k=tuple((a+h*b)%4 for a,b in zip(z,v));g[k]=g.get(k,0)-w
        d=g
    return d

for p in product(range(4),repeat=3):
    u=symbol(p,transverse)
    ck(0<=u<=9)
    ck((u==0)==(p[0]==p[1]==p[2]))
    ck(u==symbol((p[2],p[0],p[1]),transverse))
    ck(u==9-sum(co(p,tuple(int(i==k)-int(j==k) for k in range(3))) for i,j in product(range(3),repeat=2)))

rng=Random(369)
for rep in range(32):
    L=12+2*(rep%5);t=1;J=L-2*t
    r=[Q(1),Q(0)]+[Q(rng.randrange(1,9),10) for _ in range(4)]
    p=[tuple(rng.randrange(4) for _ in range(3)) for _ in r]
    A=[[Q(rng.randrange(0,6),7)**2 for _ in r] for _ in r] # |A_ij|^2
    Z=sum(x**L for x in r)
    pairs=[]
    for i,j in product(range(len(r)),repeat=2):
        lo,hi=sorted((r[i],r[j]))
        if lo==0 or lo==hi: continue
        y=lo/hi; W=A[i][j]*lo**t*hi**(L-t)/(2*Z)
        pairs.append((y,W,tuple(x-y for x,y in zip(p[i],p[j]))))
    def C(n,z):
        return sum(A[i][j]*co(tuple(x-y for x,y in zip(p[i],p[j])),z)*(r[i]**(t+n)*r[j]**(L-t-n)+r[j]**(t+n)*r[i]**(L-t-n)) for i,j in product(range(len(r)),repeat=2))/(2*Z)
    def D(n,z): return C(n,z)-2*C(n+1,z)+C(n+2,z)
    F=sum(w for _,w,_ in pairs)
    ck(F<=C(0,(0,0,0)))
    for n in (0,1,3):
        for z in ((0,0,0),(1,0,0),(0,2,1),(3,2,1)):
            main=sum(w*(1-y)**2*y**n*co(k,z) for y,w,k in pairs)
            mirror=sum(w*(1-y)**2*y**(J-n-2)*co(k,z) for y,w,k in pairs)
            ck(D(n,z)==main+mirror)
            ck(abs(mirror)<=4*F/Q((J-n)**2))
        for ds,m in product((directions,transverse),(0,1,2,3)):
            c=coeffs(m,ds)
            val=sum(w*(1-y)**2*y**n*symbol(k,ds)**m for y,w,k in pairs)
            folded=sum(w*(1-y)**2*(y**n+y**(J-n-2))*symbol(k,ds)**m for y,w,k in pairs)
            # Evaluate the folded polynomial via the already verified spectral trace expansion.
            via=sum(w*(1-y)**2*(y**n+y**(J-n-2))*sum(a*co(k,z) for z,a in c.items()) for y,w,k in pairs)
            ck(via==folded);ck(val<=folded)
            ck(folded-val<=12**m*4*F/Q((J-n)**2))
            for R,H in ((Q(1,2),2),(Q(3,4),4),(Q(9,10),8)):
                band=sum(w*(1-y)**2 for y,w,k in pairs if y>=R and symbol(k,ds)>=H)
                ck(R**n*H**m*band<=val)

# Sharp finite-period countercontrol: three charged transitions in each orbit.
# Vacuum -> base has ratio 1/256; active pair has eigenvalues 1/2 and
# (1-1/L)/2. All fixed moments see only the base as L grows.
# The active transitions dominate late D despite their vanishing absolute mass.
# Exact C3 exponents for B = sum_k omega^(-k)(|base_k><vac|+|plus_k><minus_k|).
# Both transferred momenta are 2e_k mod 4, so transverse filtering
# multiplies both by the same nonzero symbol, preserving the countercontrol.
for k in range(3):
    ck((-(k-1))%3==(-k+1)%3)
    base_p=tuple(2*int(i==k) for i in range(3))
    plus_p=tuple(int(i==k) for i in range(3))
    minus_p=tuple(-a for a in plus_p)
    ck(tuple((a-b)%4 for a,b in zip(plus_p,minus_p))==base_p)
    ck(symbol(base_p,transverse)==8)
rows=[]
for L in (16,24,32,48,64,96,128):
    j=L//4;J=L-2
    x=Q(1,256);y=1-Q(1,L)
    Z=1+3*x**L+3*Q(1,2)**L+3*(y/2)**L
    base=3*x*(1-x)**2*(x**j+x**(J-j-2))/(2*Z)
    active=3*Q(1,2)**L*y*(1-y)**2*(y**j+y**(J-j-2))/(2*Z)
    ratio=(base*(1-x)**2/x+active*(1-y)**2/y)/(base+active)
    ck(base>0 and active>0)
    ck(active/base >= Q(2)**L/(8*L**2))
    ck(ratio <= (1-y)**2/y + 256*base/active)
    rows.append((L,float(active/(active+base)),float(ratio)))
print(f'{count} exact checks PASS')
for row in rows: print(*row)
