"""TG71: original SU2 singleton neutral-score and paired-mark checks.
Exterior quadrature is a finite fixture, not full Wilson Gibbs integration.
"""
import itertools as it
import numpy as np
import sympy as sy
from scipy.special import ive, roots_jacobi, logsumexp

checks = 0

def check(ok):
    global checks
    assert bool(ok), checks
    checks += 1

# Riccati crossing and asymptotic algebra (x=1/t).
t,u,x=sy.symbols('t u x',positive=True)
check(sy.expand(t*t-t+1-(t-sy.Rational(1,2))**2)==sy.Rational(3,4))
sym_s=sy.symbols("s",real=True)
check(sy.expand(-(2*sym_s**2)/t+2/t-2*(1-sym_s**2)/t)==0)
M=1-3*x/2+3*x*x/8+3*x**3/8
check(sy.series(1-3*x*M-M*M+x*x*sy.diff(M,x),x,0,4).removeO()==0)
check(sy.expand(M-x*sy.diff(M,x))==1-3*x*x/8-3*x**3/4)
a,b,c,d,p,q=sy.symbols('a b c d p q')
check(sy.expand((a+b)*(c+d)-a*c-a*d-b*c-b*d)==0)
check(sy.expand((a+p)-2*(b+p)+(c+p)-(a-2*b+c))==0)
check(sy.expand((a+p)-(b+p)-(a-b))==0)

# One-link Bessel functions: s=(t m)' and s'=2m'+t m''.
def ms(t):
    t=np.asarray(t,dtype=float)
    safe=np.where(t==0,1,t)
    m=np.where(t==0,0,ive(2,safe)/ive(1,safe))
    mp=np.where(t==0,.25,1-m*m-3*m/safe)
    return m,mp,m+t*mp

for z in np.geomspace(.0001,1000,241):
    m,mp,s=ms(z)
    check(0<s<1 and mp>0)
    # s' = 2 - (2*t*m+3)*s/t; cancellation at large t.
    sp=2-(2*z*m+3)*s/z
    check(sp>0)
    check(0<z*(1-m)<1.5)
    if z>=30:
        check(abs(z*z*(1-s)-.375)<.04)

# Mixed scalar neutral response on the actual total deficit coordinate.
for beta in (1.,4.,16.,64.):
    T=6*beta
    def action(B):
        t=T-B
        return (T+np.log(ive(1,T)/T))-(t+np.log(ive(1,t)/t))
    def score(B):
        return T*ms(T)[0]-(T-B)*ms(T-B)[0]
    for f,g in it.product((.05,.10,.20),repeat=2):
        B,C=T*f,T*g
        e=action(B+C)-action(B)-action(C)
        v=score(B+C)-score(B)-score(C)
        check(e<0 and v<0)
        if beta>=16: check(abs(v)<abs(e))

# Six genuine unit staples in a common quaternion frame.
rng=np.random.default_rng(36971)
xx,ww=roots_jacobi(100,.5,.5)
for beta in (.25,1.,4.,10.,30.,100.):
    T=6*beta; mT,_,sT=ms(T)
    for k in range(32):
        w=rng.normal(size=(6,4))*((k+1)/32)
        w[:,0]+=2
        w/=np.linalg.norm(w,axis=1)[:,None]
        S=w.sum(axis=0); r=np.linalg.norm(S); n=S/r; z=beta*r
        alpha=w@n; perp=w-alpha[:,None]*n; ds=beta*(1-alpha)
        m,mp,s=ms(z); h=m*ds+beta*(1-m)
        h0=beta*(1-mT); dh0=beta*(1-sT)
        dh=s*ds+beta*(1-s)
        B=beta*(6-r); A=T*mT-z*m; loss=B-A
        check(abs(ds.sum()-B)<1e-10)
        check(abs((h-h0).sum()-A)<1e-10)
        check(-1e-11<=loss<=min(B,1.5)+1e-11)
        check(np.max(abs(h-beta*(1-m*alpha)))<1e-10)
        check(np.max(abs(dh-beta*(1-s*alpha)))<1e-10)
        check(np.max(abs((dh-dh0-ds)-((s-1)*ds+beta*(sT-s))))<1e-10)
        v=rng.normal(size=6); v-=v.mean()
        check(abs(v@h-m*(v@ds))<1e-10)
        check(abs(v@dh-s*(v@ds))<1e-10)
        wt=ww*np.exp(z*(xx-1)); wt/=wt.sum()
        # Uniform S2 angular averaging at fixed radial coordinate.
        hmean=beta*(1-alpha[:,None]*xx[None,:])
        mu=hmean@wt
        Cr=(hmean-mu[:,None])*wt[None,:]@(hmean-mu[:,None]).T
        Ca=beta**2*(wt@(1-xx**2))/3*(perp@perp.T)
        check(np.max(abs(mu-h))<2e-9)
        check(np.max(abs(Cr-beta**2*mp*np.outer(alpha,alpha)))<2e-9)
        check(np.max(abs(Ca@np.ones(6)))<2e-9)
        check(np.max(abs(h-(Cr+Ca)@np.ones(6)-dh))<2e-8)

# Original periodic 4D plaquette incidence, including both reflected histories.
N=3; L=12; dims=(N,N,N,2*L)
points=list(it.product(*(range(n) for n in dims)))
index={p:i for i,p in enumerate(points)}
def edge(p,j): return 4*index[p]+j
def shift(p,j): return tuple((x+(i==j))%dims[i] for i,x in enumerate(p))
faces=[]; owners=[]
for p in points:
    for i,j in it.combinations(range(4),2):
        faces.append([edge(p,i),edge(shift(p,i),j),edge(shift(p,j),i),edge(p,j)])
        owners.append((p,i,j))
faces=np.array(faces); owners={p:i for i,p in enumerate(owners)}
placements=[2,4,6,8,10,22,20,18,16,14]
selected=[edge((0,0,0,k),0) for k in placements]
mask=np.isin(faces,selected); check(np.max(mask.sum(axis=1))==1)
incident=[np.flatnonzero((faces==e).any(axis=1)) for e in selected]
check(all(len(I)==6 for I in incident))
marks=[owners[((0,0,0,k),0,1)] for k in placements]
check(all(p in I for p,I in zip(marks,incident)))
untouched=~mask.any(axis=1)

def mul(a,b):
    a0,av=a[...,0:1],a[...,1:]; b0,bv=b[...,0:1],b[...,1:]
    return np.concatenate((a0*b0-(av*bv).sum(axis=-1,keepdims=True),a0*bv+b0*av+np.cross(av,bv)),axis=-1)

def tr(U,F):
    A=U[F].copy(); A[:,2:,1:]*=-1
    return mul(mul(mul(A[:,0],A[:,1]),A[:,2]),A[:,3])[:,0]

# Finite exterior quadrature: every retained fixture uses all original faces.
# Not an equilibrium sample and not evidence of physical decay.
fixtures=[]
for k in range(9):
    U=np.zeros((4*len(points),4)); U[:,0]=1
    active=np.unique(faces[mask.any(axis=1)])
    active=np.setdiff1d(active,selected)
    U[active,1:]=rng.normal(size=(len(active),3))*.06*(1+k/8)
    U/=np.linalg.norm(U,axis=1)[:,None]
    rest=np.sum(1-tr(U,faces[untouched]))
    ws=[]
    for e,I in zip(selected,incident):
        w=[]
        for q0 in np.eye(4):
            U[e]=q0; w.append(tr(U,faces[I]))
        U[e]=[1,0,0,0]; w=np.array(w).T
        check(np.max(abs(np.linalg.norm(w,axis=1)-1))<1e-12)
        ws.append(w)
    fixtures.append((rest,ws))

cu=np.array([1,0,-2,0,1]); cv=np.array([0,1,0,-1,0]); delta=.37

def evaluate(beta,delta=delta):
    logw=[]; W=[]; dW=[]; score=[]; classical=[]; correction=[]; MQ=[]; ME=[]
    for rest,ws in fixtures:
        h=[]; dh=[]; hc=[]; A=beta*rest; Ac=beta*rest; Xi=0.; ell=-beta*rest
        for w,I,p in zip(ws,incident,marks):
            S=w.sum(axis=0); r=np.linalg.norm(S); t=beta*r
            m,_,s=ms(t); alpha=w@(S/r)
            i=int(np.flatnonzero(I==p)[0])
            h.append(beta*(1-m*alpha[i])); dh.append(beta*(1-s*alpha[i]))
            hc.append(beta*(1-alpha[i])); Ac+=beta*(6-r)
            Xi+=6*beta*(1-ms(6*beta)[0])-t*(1-m)
            ell+=-6*beta+t+np.log(2*ive(1,t)/t)
            A+=beta*(6-r*m)
        h=np.array(h).reshape(2,5); dh=np.array(dh).reshape(2,5)
        U=h@cu; V=h@cv; dU=dh@cu; dV=dh@cv
        hc=np.array(hc).reshape(2,5); Q=h-hc; eps=dh-hc
        QU=Q@cu; QV=Q@cv; EU=eps@cu; EV=eps@cv
        MQ.append(QU[0]*U[1]+U[0]*QU[1]-delta*(QV[0]*V[1]+V[0]*QV[1]))
        ME.append(EU[0]*U[1]+U[0]*EU[1]-delta*(EV[0]*V[1]+V[0]*EV[1]))
        classical.append(Ac); correction.append(Xi)
        check(abs(A-Ac+Xi-10*6*beta*(1-ms(6*beta)[0]))<1e-9)
        W.append(U.prod()-delta*V.prod())
        dW.append(dU[0]*U[1]+U[0]*dU[1]-delta*(dV[0]*V[1]+V[0]*dV[1]))
        logw.append(ell); score.append(A)
    w=np.exp(logw-logsumexp(logw)); W=np.array(W); A=np.array(score)
    cov=lambda v:w@(W*np.array(v))-(w@W)*(w@np.array(v))
    der=w@dW-cov(A)
    split=2*(w@W)-w@np.array(MQ)+w@np.array(ME)-cov(classical)+cov(correction)
    check(abs(der-split)<1e-9)
    return w@W,der

for beta in (.5,1.,2.,4.,8.,16.,32.):
    value,der=evaluate(beta); eps=1e-5
    fd=(evaluate(beta*np.exp(eps))[0]-evaluate(beta*np.exp(-eps))[0])/(2*eps)
    check(abs(fd-der)<2e-7*(1+abs(der)))
    E,dE=evaluate(beta,0.); EminusD,dEmD=evaluate(beta,1.)
    D=E-EminusD; dD=dE-dEmD
    if abs(D)>1e-10:
        R=E/D
        z,dz=evaluate(beta,R)
        check(abs(z)<1e-10*(1+abs(R)))
        check(abs(dz/D-(dE-R*dD)/D)<1e-8*(1+abs(R)))
print(f'{checks} controls PASS')
