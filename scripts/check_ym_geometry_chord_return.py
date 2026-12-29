#!/usr/bin/env python3
"""PM49-51: source neutral spectrum, conditional SM running, literal Wilson swap.
No physical UV matching, equilibrium sampling or continuum gap claim.
"""
import math
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
import numpy as np
import sympy as s
from scipy.integrate import solve_ivp, quad
N=0
def ck(x):
    global N
    assert bool(x)
    N+=1
# Exact SI constants, circle/interval distinction.
hc=F('6.62607015e-34')*299792458/(F('1.602176634e-19')*10**9)
hbc=float(hc)/(2*math.pi); b0=1e-24; v=246.; mt=125.065
print('SI',hbc/mt,hbc/b0,hbc/(mt*math.pi*b0),math.pi*b0*10000/hbc)
# Original source trace metric and actual Cartan mass operator.
K=s.diag(1,12,12,4)
p=s.Matrix([0,2,1,1]); c=s.Matrix([0,2,-2,0]); u=s.Matrix([-s.Rational(1,2),-1,1,-1])
V=s.Matrix.hstack(p,c,u); G=V.T*K.inv()*V
ck(G==s.Matrix([[s.Rational(2,3),s.Rational(1,6),-s.Rational(1,3)],[s.Rational(1,6),s.Rational(2,3),-s.Rational(1,3)],[-s.Rational(1,3),-s.Rational(1,3),s.Rational(2,3)]]))
ck(G.det()==s.Rational(1,6)); ck(G[2,2]-(G[2,:2]*G[:2,:2].inv()*G[:2,2])[0]==s.Rational(2,5))
Y=s.Matrix([0,s.Rational(1,6),s.Rational(1,6),-s.Rational(1,2)]); Q=Y+s.Matrix([1,0,0,0])
ck(V.T*Q==s.zeros(3,1)); ck((Y.T*K*Y)[0]==s.Rational(5,3))
for t in (.001,.01,.0246,.1,.2):
    D=np.diag([np.sqrt(1-t*t/2),np.sqrt(1-2*t*t),t]); M=D@np.array(G,float)@D
    z=np.linalg.eigvalsh(M)[0]; A=M[:2,:2]; b=M[:2,2]
    ck(abs(M[2,2]-z-b@np.linalg.solve(A-z*np.eye(2),b))<1e-12)
    ck(z<.4*t*t); ck(z>0)
    print('neutral',t,z,'rho',.4*t*t/z,'mW/mZ',np.sqrt(t*t/(4*z)))
# Declared illustrative external gauge/top inputs at 173 GeV, no measured Higgs used forward.
# One-loop SM below assumed all-heavy decoupling, only top Yukawa retained.
def beta(t,y):
    a,b,c,d,l=y
    return np.array([41*a**3/6,-19*b**3/6,-7*c**3,d*(4.5*d*d-17*a*a/12-9*b*b/4-8*c*c),24*l*l-6*d**4+3/8*(2*b**4+(b*b+a*a)**2)+l*(12*d*d-9*b*b-3*a*a)])/(16*math.pi**2)
lo=math.log(173.); hi=math.log(math.sqrt(8)*10000)
base=[.358,.648,1.166,.936,.129]
up=solve_ivp(beta,(lo,hi),base,rtol=1e-10,atol=1e-12); ck(up.success)
back=up.y[:,-1]; fw=solve_ivp(beta,(hi,lo),[*back[:4],3.],rtol=1e-10,atol=1e-12); ck(fw.success)
rev=solve_ivp(beta,(hi,lo),back,rtol=1e-10,atol=1e-12); ck(rev.success); ck(np.max(np.abs(rev.y[:,-1]-base))<1e-8)
print('SM illustrative UV target',back[-1],'C target',back[-1]/4,'IR forward lambda',fw.y[-1,-1],'C',fw.y[-1,-1]/4,'tree equivalent mass',v*math.sqrt(2*fw.y[-1,-1]))
# Literal original 4D side-three incidence and compensated stress Q.
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def cj(x):return (x[0],-x[1],-x[2],-x[3])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
axes=[tuple(int(i==j) for i in range(4)) for j in range(4)]; one=axes[0]; q8=axes+[tuple(-x for x in a) for a in axes]
pts=list(product(range(3),repeat=4)); edges=[(x,i) for x in pts for i in range(4)]
def step(x,i):return tuple((v+int(k==i))%3 for k,v in enumerate(x))
faces=[]; inc={e:[] for e in edges}
for x in pts:
    for i,j in combinations(range(4),2):
        f=[((x,i),1),((step(x,i),j),1),((step(x,j),i),-1),((x,j),-1)]
        w=3 if i==0 else 2; fi=len(faces); faces.append((f,w))
        for e,_ in f:inc[e].append(fi)
e=(pts[0],1); affected=set(g for i in inc[e] for g,_ in faces[i][0]); ck(len(affected)==19)
def tr(U,f,override=None):
    q=one
    for l,sign in f:
        a=override[1] if override and l==override[0] else U[l]
        q=mul(q,a if sign==1 else cj(a))
    return q[0]
def star(U,f):
    vs=[]; cs=[]
    for idx in inc[f]:
        face,w=faces[idx]; vs.append(tuple(tr(U,face,(f,a)) for a in axes)); cs.append(w)
    B=sum(cs); X=sum(w*(1-dot(U[f],a)) for w,a in zip(cs,vs)); P=sum(cs[i]*cs[j]*dot(sub(vs[i],vs[j]),sub(vs[i],vs[j])) for i,j in combinations(range(6),2))
    return B,X,X*X+P
rng=Random(369)
for n in range(20):
    # random actual original link configurations, plus two flat pure gauges.
    def config(flat):
        if not flat:return {f:rng.choice(q8) for f in edges}
        g={x:rng.choice(q8) for x in pts}; return {f:mul(g[f[0]],cj(g[step(*f)])) for f in edges}
    U=config(n<4); V=config(n<4); R2=dot(sub(U[e],V[e]),sub(U[e],V[e])); R=math.sqrt(R2)
    changes=[]
    for A,new in ((U,V[e]),(V,U[e])):
        A1=A.copy(); A1[e]=new; delta={}
        for f in affected:
            B,X,K0=star(A,f); _,_,K1=star(A1,f)
            shared=set(inc[e])&set(inc[f]); ck(f==e or len(shared)==1)
            w=B if f==e else faces[next(iter(shared))][1]
            template=F(w*R2,2)**2+(0 if f==e else w*(B-w)*R2)
            err=F(K1-K0)-template
            ck(abs(float(err)/(2*B+3))<=4*R*math.sqrt(2*B*X)+1e-10)
            if n<4: ck(X==0 and err==0)
            delta[f]=F(K1-K0,2*B+3)
        changes.append(delta)
    val=sum((1 if f[1] else -1)*(changes[0][f]-changes[1][f])/2 for f in affected)
    bound=2*R*sum(math.sqrt(2*star(A,f)[0]*star(A,f)[1]) for A in (U,V) for f in affected)
    ck(abs(float(val))<=bound+1e-10)
    if n<4:ck(val==0)
# Weighted Haar chord moment bound; flat orbit checks, not full Gibbs sampling.
for B in (1,4,16,64,256,1024):
    for k in (0,1,2,3):
        moment=quad(lambda r:2/math.pi*r**(k+2)*math.sqrt(max(0,1-r*r/4))*4*math.exp(-B*r*r)/(1+math.exp(-B*r*r))**2,0,2,epsabs=1e-13)[0]
        cap=4/math.pi*(2/B)**((k+3)/2)*math.gamma((k+3)/2)
        ck(moment<=cap)
print(N,'checks PASS')
