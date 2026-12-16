"""TG180: low Casimir cut arithmetic, SU2 Haar integral and leakage control.
Finite exact checks and floating diagnostics, not continuum gap verification.
"""
from fractions import Fraction as Q
from itertools import product
from math import ceil, sqrt, pi
import numpy as np
from scipy.special import ive, roots_jacobi

exact = numeric = 0
def ck(b):
    global exact
    assert b
    exact += 1

def nc(b):
    global numeric
    assert b
    numeric += 1

# Class covering: every set of >= half the links contains >= ceil(l/24)
# in one of the twelve orientation/transverse parity classes.
rng = np.random.default_rng(180)
for l in range(1, 145):
    k = (l+1)//2
    ck((k+11)//12 == (l+23)//24)
    for _ in range(12):
        counts = np.bincount(rng.integers(0,12,k), minlength=12)
        ck(int(max(counts)) >= (l+23)//24)
    ck(Q(200,10000)**l == Q(1,50)**l)
    # The SU2 Peter-Weyl dimension count.
    ck(sum(j*j for j in range(1,l+1)) == l*(l+1)*(2*l+1)//6)
    ck(sum(j*j for j in range(1,l+1)) <= l**3)
# Explicit arbitrary-label low-mean implication, with exact rational thresholds.
for n in range(1,17):
    for _ in range(60):
        xs = [Q(int(x),4) for x in rng.integers(0,17,n)]
        if sum(xs)<=n:
            ck(sum(x<=2 for x in xs)>=(n+1)//2)
# SU2 Haar integral: density (2/pi)*sqrt(1-x*x), x=cos theta.
# The Bessel value is an independent analytic expression; quadrature is diagnostic.
x,w = roots_jacobi(256,.5,.5)
x2,w2 = roots_jacobi(512,.5,.5)
for beta in (2,8,24,96,384,1536,6144):
    t=beta/24
    z=2*ive(1,t)/t
    z1=2/pi*np.dot(w,np.exp(-t*(1-x)))
    z2=2/pi*np.dot(w2,np.exp(-t*(1-x2)))
    nc(abs(z-z1)<2e-12); nc(abs(z1-z2)<2e-12)
    nc(z<=sqrt(2/pi)*(24/beta)**1.5)
    for j in range(9):
        # normalized character U_j(x), bounded by j+1.
        ch=np.ones_like(x)
        if j:
            a,b=np.ones_like(x),2*x
            for _ in range(1,j): a,b=b,2*x*b-a
            ch=b
        nc(np.max(np.abs(ch))<=j+1+1e-12)
        v=abs(2/pi*np.dot(w,np.exp(-t*(1-x))*ch))*(j+1)
        nc(v<=(j+1)**2*z+1e-12)

def corr(r,N,d):
    d%=N
    return (r**d+r**(N-d))/(1+r**N)

def coeff(q):
    h=(1-q)**2
    return [-q,h+4*q,-2*h-6*q,h+4*q,-q]

def data(r,t,q):
    N=2*t; d=t-2; L=t+1; c=coeff(q)
    z=[t+k-2 for k in range(5)]
    C=sum(c[k]*corr(r,N,z[k]) for k in range(5))
    V=sum(c[i]*c[j]*corr(r,N,z[i]-z[j]) for i,j in product(range(5),repeat=2))
    cy=sum(c[k]*corr(r,N,k) for k in range(5))
    cx=sum(c[k]*corr(r,N,z[k]+1) for k in range(5))
    ax=corr(r,N,1)
    vals=[]
    for x,y in product((-1,1),repeat=2):
        p=(1+x*y*corr(r,N,t-1))/4
        f=(r*x+r**d*y)/(1+r**(d+1)*x*y)
        g=sum(c[k]*(r**k*y+r**(L-k)*x)/(1+r**L*x*y) for k in range(5))
        vals.append((p,x,y,f,g))
        ck(abs(f-r*x)<=r**d)
    ck(sum(p for p,*_ in vals)==1)
    ck(sum(p*f for p,x,y,f,g in vals)==0)
    ck(sum(p*g for p,x,y,f,g in vals)==0)
    ck(sum(p*f*g for p,x,y,f,g in vals)==C)
    ck(sum(p*y*g for p,x,y,f,g in vals)==cy)
    ck(sum(p*x*g for p,x,y,f,g in vals)==cx)
    ck(sum(p*x*f for p,x,y,f,g in vals)==ax)
    A=sum(p*f*f for p,x,y,f,g in vals)
    B=sum(p*g*g for p,x,y,f,g in vals)
    At=sum(p*(f-ax*x)**2 for p,x,y,f,g in vals)
    Bt=sum(p*(g-cx*x)**2 for p,x,y,f,g in vals)
    ck(A==At+ax*ax); ck(B==Bt+cx*cx)
    ck(B>=cy*cy); ck(At<=r**(2*d)); ck(B<=V)
    if r>0: ck(len(set(f for p,x,y,f,g in vals))==4)
    return C,A,B,ax*ax,cx*cx,At,Bt,V,cy

# Both endpoints of the fixed grid; exact revelation can encode a distant spin.
q=Q(3,4)
ck(sum(c*Q(1,2)**k for k,c in enumerate(coeff(q)))==-Q(5,128))
for t in range(6,49):
    d0=data(Q(0),t,q); d1=data(Q(1,2),t,q)
    C,A,B,Al,Bl,At,Bt,V,cy=d1
    ck(d0[0]==0); ck(d0[1]==0); ck(d0[4]==0)
    ck(abs(cy)>=Q(5,256))
    # With exact f_beta first, both endpoints reveal X,Y, even at anchor.
    exactcost=(float(C)+sqrt(float((A+d0[1])*(B+d0[2]))))/2
    localcost=(float(C)+sqrt(float((Al+d0[3])*(Bl+d0[4])))+sqrt(float((At+d0[5])*(Bt+d0[6]))))/2
    nc(exactcost>=float(C)-1e-14 and localcost>=float(C)-1e-14)
    nc(localcost<=exactcost+1e-13)
    if t in (6,12,24,40):
        print(f't={t}: |C|={abs(float(C)):.8g}, exact={exactcost:.8g}, local={localcost:.8g}')
print(f'PASS {exact} exact rational/integer assertions; {numeric} floating checks')
