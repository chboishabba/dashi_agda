"""TG80 common local Ward contact: exact incidence/algebra and two-link Haar quadrature."""
from fractions import Fraction as Q
from itertools import product, combinations
import numpy as np
from numpy.polynomial.legendre import leggauss
from sympy import symbols, diff, simplify
ncheck=0

def ck(x):
    global ncheck
    assert x
    ncheck+=1

# Formal quotient differentiation, exact symbolic check.
x,a,d,m=symbols('x a d m',real=True)
# Treat x_u=a, x_v=d, x_uv=m; M_u=-d,M_v=-a,M_uv=x.
N=2+x*x
f=m/N
fu=-d/N-2*m*x*a/N**2
fv=-a/N-2*m*x*d/N**2
fuv=x/N+(2*x*(a*a+d*d)-2*m*(a*d+x*m))/N**2+8*m*x*x*a*d/N**3
ck(simplify(diff(fu,x)*d+diff(fu,a)*m+diff(fu,d)*(-x)+diff(fu,m)*(-a)-fuv)==0)
# The first derivative of d in the preceding calculation is x_vv=-x.
# Exact sparse conflict graph on actual 3D periodic spatial lattice.
L=4
sites=list(product(range(L),repeat=3))
def shift(x,i):return tuple((v+(j==i))%L for j,v in enumerate(x))
faces=[]; incident={}
for x0 in sites:
    for i,j in combinations(range(3),2):
        e=((x0,i),(shift(x0,j),i),(x0,j),(shift(x0,i),j))
        k=len(faces);faces.append(e)
        for v in e:incident.setdefault(v,set()).add(k)
blocks=[f[:2] for f in faces]
scopes=[set().union(*(incident[e] for e in p)) for p in blocks]
colors=[]
for p in range(len(blocks)):
    forbidden={colors[q] for q in range(p) if scopes[p]&scopes[q]}
    colors.append(next(c for c in range(len(faces)) if c not in forbidden))
for p,q in combinations(range(len(faces)),2):
    if colors[p]==colors[q]:ck(not(scopes[p]&scopes[q]))
ck(max(colors)+1<=112) # <=7 faces per block, <=16 chosen blocks per face
# Explicit full 4D face incidence; even slices and one spatial colour.
T=4
f4=[]
for p0 in product(range(T),range(L),range(L),range(L)):
    for i,j in combinations(range(4),2):
        def sh(k):return tuple((v+(a==k))%L for a,v in enumerate(p0))
        f4.append({(p0,i),(sh(j),i),(p0,j),(sh(i),j)})
for c in set(colors):
    selected={}
    for t in range(0,T,2):
        for p,block in enumerate(blocks):
            if colors[p]==c:
                for e,i in block:selected[((t,*e),i+1)]=(t,p)
    for f4p in f4:ck(len({selected[e] for e in f4p if e in selected})<=1)
# Exact covariance subtraction on arbitrary rational distributions of independent
# conditional fibre variables with varying means and variances; constant Gram.
for a,b,c in product(range(1,9),repeat=3):
    # Four-point fibre with mean-zero orthogonal coordinate signs X,Y.
    # h= X/a + padding, use rational Pythagorean normalized h with h^2 mean 1.
    t=Q(a,b+c); A=(1-t*t)/(1+t*t); B=2*t/(1+t*t)
    if not A:continue
    for z in (Q(1,3),Q(2,5),Q(3,7)):
        hs=[];bs=[];ws=[]
        for e,pe in ((0,z),(1,1-z)):
            for X,Y in product((-1,1),repeat=2):
                AA,BB=(A,B) if e==0 else (B,A)
                H=AA*X+BB*Y; V=X/AA+e*c
                hs.append(H);bs.append(V);ws.append(pe/4)
        mean=lambda v:sum(w*x for w,x in zip(ws,v))
        var=lambda v:mean([(x-mean(v))**2 for x in v])
        ck(mean(hs)==0);ck(var(hs)==1);ck(mean([h*b for h,b in zip(hs,bs)])==1)
        ck(var(bs)-var([b-h for b,h in zip(bs,hs)])==1)
# Continuous local SU(2)^2 quadrature. Aligned literal exterior, and s=0.
def nodes(k,p):
    x,w=leggauss(k);u=(x+1)/2;w=w/2
    ang=2*np.pi*np.arange(p)/p
    U,A,B=np.meshgrid(u,ang,ang,indexing='ij')
    q=np.stack([np.sqrt(U)*np.cos(A),np.sqrt(U)*np.sin(A),np.sqrt(1-U)*np.cos(B),np.sqrt(1-U)*np.sin(B)],axis=-1).reshape(-1,4)
    return q,np.repeat(w/(p*p),p*p)
def left(q,j):
    w,x,y,z=q.T
    return np.stack(((-x,w,-z,y),(-y,z,w,-x),(-z,-y,x,w))[j],axis=1)
def local(b,s,k=8,p=12):
    u,w=nodes(k,p);v=u; x=u@v.T
    a=2*b+3*s # all other five literal staples aligned
    W=w[:,None]*w[None,:]*np.exp(a*(u[:,0,None]+v[None,:,0]-2)+s*(x-1));W/=W.sum()
    N=2+x*x; H=np.zeros_like(x)
    for i,j in product(range(3),repeat=2):
        du=left(u,i);dv=left(v,j); xu=du@v.T;xv=u@dv.T;M=du@dv.T
        F=M/N;Fu=-xv/N-2*M*x*xu/N**2;Fv=-xu/N-2*M*x*xv/N**2
        Fuv=x/N+(2*x*(xu*xu+xv*xv)-2*M*(xu*xv+x*M))/N**2+8*M*x*x*xu*xv/N**3
        Su=-a*du[:,0,None]-s*xu;Sv=-a*dv[None,:,0]-s*xv
        H+=Fuv-Su*Fv-Sv*Fu+(Su*Sv+s*M)*F
    flat=lambda A:np.broadcast_to(A,x.shape).ravel()
    cols=[np.ones_like(x),H]+[u[:,i,None] for i in range(4)]+[v[None,:,i] for i in range(4)]+[x]
    A=np.column_stack([flat(a) for a in cols]); ww=np.sqrt(W.ravel()); h=H.ravel();xx=x.ravel()
    inner=lambda f,g:np.dot(W.ravel(),f*g)
    # Include x in span, preserving pairing with every affected face.
    z=xx**2;coef=np.linalg.lstsq(A*ww[:,None],z*ww,rcond=1e-11)[0];g=z-A@coef;g/=np.sqrt(inner(g,g))
    K=65536*(1+b)**2;hp=h+np.sqrt(K-inner(h,h))*g
    # Check the raw Haar identities independently of padding.
    err=max(abs(inner(h,np.ones_like(h))),abs(inner(h,xx)-1),*(abs(inner(h,A[:,i])) for i in range(2,10)))
    ck(err<3e-4)
    ck(abs(inner(hp,hp)-K)<1e-5)
    ck(abs(inner(hp,xx)-1)<3e-4)
    ck(abs(inner(hp,np.ones_like(hp)))<3e-4)
    print('local b,s',b,s,'Haar identity residual',err,'padded norm',inner(hp,hp))
for b,s in ((0,0),(1,0),(1,1),(2,1)):
    local(b,s,10,16) if b==2 else local(b,s)
# Exact doubled-period local smoothing: no shorter-period excited trace ratio.
for a,b,c in product(range(1,10),repeat=3):
    r=[Q(1),Q(a,10),Q(b,10),Q(c,10)]
    for T in (4,6,8,10,16):
        Z=sum(x**T for x in r);ZL=sum(x**(2*T) for x in r)
        p=[x**T/Z for x in r];pL=[x**(2*T)/ZL for x in r]
        purity=ZL/Z**2;eps=1-p[0];epsL=1-pL[0]
        loss=sum(pL[i]*(r[i]**-2-1) for i in range(1,4))
        for x in r[1:]:ck(x**(T-2)*(1-x*x)<=Q(2,T))
        ck(purity*loss<=2*eps*(1-eps)/T)
        ck(purity*epsL<=eps**2)
        ck(purity**2*loss*epsL<=2*eps**3*(1-eps)/T)
print(ncheck,'controls PASS; 16 numerical local Haar controls, remainder exact')
