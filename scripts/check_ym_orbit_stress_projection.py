"""PM31-33: literal SU2 stress orbit degree and weighted consumer projection.
Exact finite checks, plus floating von Mises diagnostics; not a mass-gap test.
"""
from fractions import Fraction as Q
from itertools import product
import sympy as S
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

def basis(c,s):
    x=c*c-s*s; y=2*c*s
    return [Q(1),x,y,x*x-y*y,2*x*y]

axes=[tuple(Q(int(i==j)) for i in range(4)) for j in range(4)]
q8=axes+[sc(-1,x) for x in axes]
angles=[(Q(1),Q(0)),(Q(0),Q(1))]+[((1-Q(t)**2)/(1+Q(t)**2),2*Q(t)/(1+Q(t)**2)) for t in (Q(1,5),Q(-2,5),Q(3,7),Q(4,7),Q(-1,3),Q(2,3),Q(5,4),Q(-7,3))]
# Original periodic 4D Wilson link/face inventory, not a common exterior.
N=3
sites=list(product(range(N),repeat=4))
links=[(x,i) for x in sites for i in range(4)]
idx={e:i for i,e in enumerate(links)}
def shift(x,i):
    y=list(x); y[i]=(y[i]+1)%N; return tuple(y)
faces=[]; kinds=[]
for x in sites:
    for i in range(4):
        for j in range(i+1,4):
            faces.append([idx[x,i],idx[shift(x,i),j],idx[shift(x,j),i],idx[x,j]])
            kinds.append(i==0)

def stress(q,s,beta):
    B=[Q(0)]*len(q); R=[(Q(0),)*4 for _ in q]; traces=[]
    for f,temporal in zip(faces,kinds):
        w=beta if temporal else s
        p=[q[f[0]],q[f[1]],conj(q[f[2]]),conj(q[f[3]])]
        tr=mul(mul(p[0],p[1]),mul(p[2],p[3]))[0]; traces.append(tr)
        for j,e in enumerate(f):
            v=mul(mul(p[(j+1)%4],p[(j+2)%4]),p[(j+3)%4])
            if j<2: v=conj(v)
            ck(dot(q[e],v)==tr)
            R[e]=add(R[e],sc(w,v)); B[e]+=w
    out=[]
    for e,r in enumerate(R):
        z=dot(q[e],r); x=B[e]-z
        k=2*B[e]*x-dot(r,r)+z*z
        ck(k==x*x+B[e]*B[e]-dot(r,r))
        out.append((1 if links[e][1]!=0 else -1)*k/(2*B[e]+3))
    return out

# Verify each individual original star, including all exterior stars, lies
# in the five-dimensional orbit space. Use exact rational interpolation
# at five distinct angular points, then check the other five.
M=S.Matrix([basis(*a) for a in angles[:5]])
Mi=M.inv()
for direction,loc,s,beta in [(1,0,Q(2),Q(3)),(2,1,Q(3,2),Q(3)),(3,2,Q(0),Q(2))]:
    layer=[e for e,(x,i) in enumerate(links) if i==direction and x[direction]==loc]
    bases=[[q8[(i*(7-4*j)+i//(9-2*j)+2*j)%8] for i in range(len(links))] for j in range(2)]
    frames=[]
    for n,e in enumerate(layer):
        u=q8[(n*3)%8]; v=axes[(n*3+1)%4]
        frames.append((e,u,v,Q(3,5),Q(4,5)))
    vals=[[],[]]
    for c,t in angles:
        a,b=[x.copy() for x in bases]
        for e,u,v,al,ga in frames: a[e],b[e]=rotate(u,v,al,ga,c,t)
        vals[0].append(stress(a,s,beta)); vals[1].append(stress(b,s,beta))
    for values in vals:
        coeff=Mi*S.Matrix(values[:5])
        for row,ang in zip(values[5:],angles[5:]):
            pred=S.Matrix([basis(*ang)])*coeff
            for x,y in zip(row,pred): ck(x==y)

# Exact positive symmetric orbit quadrature with rational circle points.
# Use t (double angle) coordinates directly; include both signs of sin t.
pts=[(Q(1),Q(0)),(Q(-1),Q(0)),(Q(0),Q(1)),(Q(0),Q(-1))]
for u in [Q(1,2),Q(1,3),Q(2,5),Q(3,4)]:
    c=(1-u*u)/(1+u*u); s=2*u/(1+u*u)
    pts.extend([(c,s),(c,-s)])
for seed in range(16):
    ww=[Q(1+(i//2+seed)%7) if i>=4 else Q(1+seed%3) for i in range(len(pts))]
    # first two cos points have zero sine; each remaining pair has equal weight
    Z=sum(ww); ww=[w/Z for w in ww]
    def E(x): return sum(w*v for w,v in zip(ww,x))
    x=[p[0] for p in pts]; y=[p[1] for p in pts]
    cs2=[2*c*c-1 for c in x]; sn2=[2*c*t for c,t in pts]
    cols=[[Q(1)]*len(pts),x,y,cs2,sn2]
    W=[Q((i*i+seed*i+3)%19-9,3) for i in range(len(pts))]
    k=[Q((seed+2*i)%11-5,4) for i in range(5)]
    K=[sum(k[j]*cols[j][i] for j in range(5)) for i in range(len(pts))]
    G=S.Matrix([[E([a*b for a,b in zip(u,v)]) for v in cols] for u in cols])
    rhs=S.Matrix([E([a*b for a,b in zip(W,u)]) for u in cols])
    coeff=G.inv()*rhs
    Wp=[sum(coeff[j]*cols[j][i] for j in range(5)) for i in range(len(pts))]
    for col in cols: ck(E([(a-b)*v for a,b,v in zip(W,Wp,col)])==0)
    ck(E([a*b for a,b in zip(W,K)])==E([a*b for a,b in zip(Wp,K)]))
    ck(E([v*v for v in W])==E([v*v for v in Wp])+E([(a-b)**2 for a,b in zip(W,Wp)]))
    for j in (0,1,3):
        for l in (2,4): ck(G[j,l]==0)
    xi=[1-c for c in x]
    for i in range(len(pts)):
        ck(K[i]-sum(k[j] for j in (0,1,3))==-(k[1]+4*k[3])*xi[i]+(k[2]+2*k[4])*y[i]+2*k[3]*xi[i]**2-2*k[4]*xi[i]*y[i])
    # Exact signed covariance, independent of the constant part of W or K.
    cov=E([a*b for a,b in zip(W,K)])-E(W)*E(K)
    ck(cov==sum(k[j]*(E([a*b for a,b in zip(W,cols[j])])-E(W)*E(cols[j])) for j in range(1,5)))

# Independent floating von Mises checks; no certified numerical enclosure.
t=2*np.pi*np.arange(32768)/32768
num=0
for rho in [0,.01,.1,1,2,5,10,30,100,300,1000]:
    w=np.exp(rho*(np.cos(t)-1)); w/=w.sum()
    def E(v): return float(np.dot(w,v))
    x=1-np.cos(t); y=np.sin(t)
    for p in range(1,5):
        # conservative analytical constants, from Gaussian envelope
        Cp=max(4**p,2**p*np.exp(.5)*np.pi**(2*p+1)*float(S.gamma(S.Rational(2*p+1,2)))/(2**(2*p+1.5)))
        assert E(x**p)<=Cp/(1+rho)**p+1e-14; num+=1
    assert E(y*y)<=2/(1+rho)+1e-14; num+=1
    if rho:
        assert abs(E(y*y)-ive(1,rho)/ive(0,rho)/rho)<2e-12; num+=1
    for n in range(1,5):
        f=np.sin(n*t)+.3*np.cos((n+1)*t)
        fp=n*np.cos(n*t)-.3*(n+1)*np.sin((n+1)*t)
        assert abs(rho*E(f*y)-E(fp))<2e-11; num+=1
        assert abs(rho*E(f*np.sin(2*t))-2*E(fp*np.cos(t)-f*y))<2e-11; num+=1
print(f'{checks} exact assertions and {num} floating diagnostics PASS')
