"""PM28-30: exact pair orbit algebra, and finite Fourier diagnostics.
Not sampling continuous Wilson equilibrium or a mass-gap test.
"""
from fractions import Fraction as Q
from itertools import product
from math import pi
import numpy as np
from scipy.special import ive

checks=0

def ck(ok):
    global checks
    assert ok
    checks+=1

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sc(c,x): return tuple(c*a for a in x)
def conj(x): return (x[0],-x[1],-x[2],-x[3])
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)

def rotate(u,v,alpha,gamma,c,s):
    U=add(sc(c,u),sc(s,v)); V=add(sc(-s,u),sc(c,v))
    return add(sc(alpha,U),sc(gamma,V)),add(sc(alpha,U),sc(-gamma,V))

axes=[tuple(Q(int(i==j)) for i in range(4)) for j in range(4)]
q8=axes+[sc(-1,x) for x in axes]
cs=[(Q(1),Q(0)),(Q(0),Q(1)),(Q(-1),Q(0)),(Q(0),Q(-1)),
    (Q(3,5),Q(4,5)),(Q(5,13),Q(-12,13)),(Q(-8,17),Q(15,17))]
for u,v in product(q8,repeat=2):
    if dot(u,v): continue
    for alpha,gamma in [(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13))]:
        q,r=rotate(u,v,alpha,gamma,1,0)
        for c,s in cs:
            x,y=rotate(u,v,alpha,gamma,c,s)
            ck(dot(x,x)==dot(y,y)==1)
            ck(dot(x,y)==dot(q,r)==alpha*alpha-gamma*gamma)
            xp,yp=rotate(u,v,alpha,gamma,-c,-s)
            ck(xp==sc(-1,x) and yp==sc(-1,y))
            for d,t in cs[:4]:
                U=add(sc(c,u),sc(s,v)); V=add(sc(-s,u),sc(c,v))
                ck(rotate(U,V,alpha,gamma,d,t)==rotate(u,v,alpha,gamma,c*d-s*t,s*d+c*t))

# Literal periodic four-dimensional Wilson action and SU(2) compensated
# stress on side 3. Two independently specified frozen exteriors.
N=3
sites=list(product(range(N),repeat=4))
links=[(x,i) for x in sites for i in range(4)]
idx={e:i for i,e in enumerate(links)}
def shift(x,i):
    y=list(x); y[i]=(y[i]+1)%N; return tuple(y)
faces=[]; couplings=[]
for x in sites:
    for i in range(4):
        for j in range(i+1,4):
            faces.append([idx[x,i],idx[shift(x,i),j],idx[shift(x,j),i],idx[x,j]])
            couplings.append(3 if i==0 else 2)
layer=[e for e,(x,i) in enumerate(links) if i==1 and x[1]==0]
base1=[q8[(i*7+i//9)%8] for i in range(len(links))]
base2=[q8[(i*3+i//7+2)%8] for i in range(len(links))]
frames=[]
for n,e in enumerate(layer):
    u=q8[(n*3)%8]; v=axes[(n*3+1)%4]
    frames.append((e,u,v,Q(3,5),Q(4,5)))

def fixture(c,s):
    x=base1.copy(); y=base2.copy()
    for e,u,v,a,b in frames: x[e],y[e]=rotate(u,v,a,b,c,s)
    return x,y

def action_stress(q):
    A=0; B=[0]*len(q); R=[(Q(0),)*4 for _ in q]; trace=[]
    for f,w in zip(faces,couplings):
        p=[q[f[0]],q[f[1]],conj(q[f[2]]),conj(q[f[3]])]
        tr=mul(mul(p[0],p[1]),mul(p[2],p[3]))[0]
        trace.append(tr); A+=w*tr
        for j,e in enumerate(f):
            v=mul(mul(p[(j+1)%4],p[(j+2)%4]),p[(j+3)%4])
            if j<2: v=conj(v)
            ck(dot(q[e],v)==tr)
            R[e]=add(R[e],sc(w,v)); B[e]+=w
    K=0
    for e,r in enumerate(R):
        z=dot(q[e],r); x=B[e]-z
        stress=2*B[e]*x-(dot(r,r)-z*z)
        ck(stress==x*x+B[e]*B[e]-dot(r,r))
        ck(0<=stress<=2*B[e]*x)
        K+=(1 if links[e][1]!=0 else -1)*stress/(2*B[e]+3)
    # Gauge-invariant plaquette products: finite algebra fixture, not BC5 data.
    W=trace[3]*trace[9]-Q(2,3)*trace[4]*trace[18]
    return A,K,W

vals={}
for c,s in cs+[(Q(-3,5),Q(-4,5)),(Q(0),Q(1)),(Q(3,5),Q(-4,5))]:
    q,r=fixture(c,s)
    x=action_stress(q); y=action_stress(r)
    vals[c,s]=(x[0]+y[0],(x[1]-y[1])*(x[2]-y[2])/2,x,y)
A0=(vals[1,0][0]+vals[0,1][0])/2
Ac=(vals[1,0][0]-vals[0,1][0])/2
c,s=Q(3,5),Q(4,5)
As=(vals[c,s][0]-A0-Ac*(c*c-s*s))/(2*c*s)
for (c,s),(A,F,x,y) in vals.items(): ck(A==A0+Ac*(c*c-s*s)+As*2*c*s)
ck(vals[Q(3,5),Q(4,5)]==vals[Q(-3,5),Q(-4,5)])

# Exact finite orbit normalization and cancellation under the actual
# Boltzmann weights on a discrete even cycle. These test the orbit
# averaging identity, not continuous Wilson sampling.
for n in range(2,20):
    for offset in range(n):
        weights=[Q(1+(j-offset)%n) for j in range(n)]
        f=[Q((j*j+3*j+offset)%17-8) for j in range(n)]
        avg=sum(w*v for w,v in zip(weights,f))/sum(weights)
        for k in range(n):
            ck(avg==sum(weights[(j+k)%n]*f[(j+k)%n] for j in range(n))/sum(weights))

# Numerical independent quadrature of the von Mises orbit. Signed cosine
# coefficients retained; all sine and odd-angle contributions cancel.
# Also check the uniform gain mgf and Bessel-ratio bounds on a broad grid.
phi=2*pi*np.arange(65536)/65536
num=0
for R in [0,.01,.1,1,3,10,30,100,300,1000]:
    w=np.exp(R*(np.cos(phi)-1)); Z=w.sum()
    for k in range(1,9):
        ratio=ive(k,R)/ive(0,R)
        assert abs(np.dot(w,np.cos(k*phi))/Z-ratio)<2e-12
        assert abs(np.dot(w,np.sin(k*phi))/Z)<2e-12
        assert -1e-14<=1-ratio<=k*k*(1-ive(1,R)/ive(0,R))+1e-12
        num+=3
    for t in [.25,.5,.75]:
        mgf=ive(0,(1-t)*R)/ive(0,R)
        assert abs(np.exp(-(1-t)*R*(1-np.cos(phi))).sum()/Z-mgf)<2e-12
        num+=1
    assert (1-ive(1,R)/ive(0,R))*(1+R)<=32
    num+=1
print(f'{checks} exact assertions and {num} floating diagnostics PASS')
