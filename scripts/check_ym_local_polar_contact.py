"""TG166. Local polar commutator, thermal contact budgets and a fixed-mark test.
Analytical definitions in Docs/physics/YMClayP408LocalPolarContact20261214.md.
"""
import numpy as np
import sympy as sp
from scipy.special import ive
from scipy.linalg import expm, eigh
from math import sqrt
import sys
rng=np.random.default_rng(166)
count=0
def check(v):
    global count
    assert v
    count+=1
def close(a,b,tol=2e-8):
    check(np.max(np.abs(a-b)) < tol*(1+np.max(np.abs(b))))
def comm(a,b):
    return a@b-b@a

def filters(z):
    small=abs(z)<.002
    w=np.where(small,1,z)
    q=np.where(small,z/12-z**3/720+z**5/30240,.5/np.tanh(w/2)-1/w)
    G=np.where(small,1-z**2/24+7*z**4/5760,w/2/np.sinh(w/2))
    e=np.where(small,1/24-7*z**2/5760+31*z**4/967680,(1-G)/w**2)
    return q,G,e
def norm(a):
    return np.linalg.norm(a,2)
z=sp.symbols('z',positive=True)
check(sp.simplify((sp.exp(z)-1)*sp.exp(-z/2)-2*sp.sinh(z/2)).rewrite(sp.exp).simplify()==0)
check(sp.limit((1-z/2/sp.sinh(z/2))/z**2,z,0)==sp.Rational(1,24))
for beta in [.3,1,2,5,10,30,60]:
    j=np.arange(70)
    p=j+beta*(ive(j+2,beta)/ive(j+1,beta)-ive(2,beta)/ive(1,beta))
    for t in np.diff(p):
        check(0<t<=1)
print('scalar/character',count,flush=True)

# Class functions on SU(2). Multiplication by normalized trace is the
# Jacobi matrix with adjacent entries 1/2. Finite exponentials here are
# matrix controls, not exact infinite dimensional Wilson integration.
for d in [3,5,7]:
  for beta in [1.5,2.5,4.]:
    j=np.arange(d)
    Z=(np.eye(d,k=1)+np.eye(d,k=-1))/2
    B=np.eye(d)-Z
    C=np.diag(ive(j+1,beta)/ive(1,beta))
    J=np.diag(j+beta*(ive(j+2,beta)/ive(j+1,beta)-ive(2,beta)/ive(1,beta)))
    M=expm(-beta*B/2)
    Mi=expm(beta*B/2)
    A=Mi@comm(J,M@M)@Mi
    close(A,-A.T)
    check(norm(A)<=4*np.sinh(beta))
    D=np.sqrt(C)@M
    U,s,Vt=np.linalg.svd(D)
    V=Vt.T
    K=D.T@D
    close(V@np.diag(s**2)@V.T,K)
    P=U.T@J@U
    Ae=V.T@A@V
    L=-2*np.log(s)
    w=L[:,None]-L[None,:]
    q,G,e=filters(w)
    close(comm(P,np.diag(s**2)),(s[:,None]*s[None,:])*Ae)
    close(w*P,G*Ae)
    close(w*e*P,e*G*Ae)
    check(norm(w*e*P)<=norm(A)/24+1e-9)
    check(np.linalg.eigvalsh(e*G).min()>-1e-10)
    check(norm(comm(J,Z))<=1)
print('polar',count,flush=True)

# Spectral row estimate including both orientations, unequal pads and ties.
for d in [3,9,29]:
  for repeat in range(20):
    h=np.sort(rng.choice(np.linspace(0,40,501),size=d))
    h-=h.min()
    if repeat%2==0: h[1]=h[0]
    def mat(sym):
        Y=rng.normal(size=(d,d))
        Y=Y+sym*Y.T
        return Y/norm(Y)
    B,A,H=mat(1),mat(-1),mat(1)
    q,G,e=filters(h[:,None]-h[None,:])
    Q=q*B+G*e*A
    contact=comm(Q,H)
    for b in (2,8,32):
        u,v=repeat%4+1,repeat%5+2
        N=2*(u+v+2*b)
        p=np.exp(-N*h)
        p/=p.sum()
        for pad in (u,v):
            cost=0
            for i in range(d):
                t=h-h[i]
                t=np.clip(t,0,None)
                W=np.exp(-(pad+b/2)*t)*(-np.expm1(-b*t))
                row=contact[i,:]*W
                check(np.linalg.norm(row)<=2*(.5+1/24)+1/(6*b)+1e-10)
                frozen=B*q[:,i,None]
                err=(q*B-frozen)*W[None,:]
                check(norm(err)<=1/(6*b)+1e-10)
                cost+=p[i]*(row@row)
            check(cost<=(2*(.5+1/24)+1/(6*b))**2+1e-9)
print('row budgets',count,flush=True)

# Four fixed site states, fixed B=I+H. Work in the moving eigenbasis.
V=np.array([[.5,.5,0,1/sqrt(2)],[.5,.5,0,-1/sqrt(2)],
            [.5,-.5,1/sqrt(2),0],[.5,-.5,-1/sqrt(2),0]])
H=np.diag([1.,-1.,0.,0.])
a=np.array([1,1,0,0])/sqrt(2)
w=a/2+np.eye(4)[2]
R=np.outer(np.eye(4)[3],w)-np.outer(w,np.eye(4)[3])
def fixed(b):
    eps=b**-4.
    h=np.array([0,b**-2.,2*b**-2.,1])
    W=V@expm(eps*R)
    K=(W*np.exp(-h))@W.T
    check(K.min()>0)
    F=W.T@H@W
    B=np.eye(4)+F
    om=h[:,None]-h[None,:]
    q,G,e=filters(om)
    inv=np.divide(1,om,out=np.zeros_like(om),where=om!=0)
    dF=comm((q+inv)*B,F)
    cF=comm(q*B,F)
    dh=np.diag(B)
    i,j=np.triu_indices(4,1)
    d=h[j]-h[i]
    dd=dh[j]-dh[i]
    # u=v=b, N=8b. Differentiate squared amplitudes by product rule.
    Z=np.exp(-8*b*h).sum()
    base=2*np.exp(-8*b*h[i]-3*b*d)*np.expm1(-b*d)**2/Z
    D=(base*F[i,j]**2).sum()
    f=4*np.sinh(b*d/2)**2
    r=(f*base*F[i,j]**2).sum()/D
    def response(T):
        return 2*((f-r)*base*F[i,j]*T[i,j]).sum()/D
    dc=response(cF)
    dlog=-8*b*dh[i]-3*b*dd+2*b*dd/np.expm1(b*d)
    dr=response(dF)+((2*b*np.sinh(b*d)*dd+(f-r)*dlog)*base*F[i,j]**2).sum()/D
    if b<=16:
        def quotient(t):
            M=np.diag(np.exp(-t*(1+np.diag(H))/2))
            L=M@K@M
            T=np.linalg.matrix_power(L,b)
            S=np.linalg.matrix_power(L,b+b//2)
            X=S@comm(H,T)@S
            Y=T@comm(comm(H,T),T)@T
            return np.sum(Y**2)/np.sum(X**2)
        close(quotient(0),r)
        step=eps*1e-4
        close((quotient(step)-quotient(-step))/(2*step),dr,2e-4)
    return r,dc,dr,D
bs=np.array([8,12,16,24,32,48,64,96,128,192,256])
data=np.array([fixed(int(b)) for b in bs])
q1=filters(np.array(1.))[0]
lim=np.array([35/11,96*q1/121,96*(1+q1)/121,11/6])
scaled=data*np.stack([bs**2,bs**-2.,bs**-2.,bs.astype(float)**10],axis=1)
print('scaled final',scaled[-1],'limit',lim)
check(np.max(abs(scaled[-1]/lim-1))<.06)
print('PASS',count)
if '--plot' in sys.argv:
    import matplotlib.pyplot as plt
    plt.rcParams.update({'svg.fonttype':'none','svg.hashsalt':'166'})
    fig,ax=plt.subplots(1,2,figsize=(9,3.45),layout='constrained')
    x=np.linspace(-14,14,501)
    q,G,e=filters(x)
    ax[0].plot(x,q,color='#116d75',label='Magnetic q')
    ax[0].plot(x,24*G*e,color='#a4461f',label='Electric 24 eG')
    ax[0].set(xlabel='Dimensionless energy difference',title='A   Filter after polar transport')
    for v,c,l in zip(data.T[:3],['#116d75','#a4461f','#58468a'],['Ratio E / D','Contact derivative','Full derivative']):
        ax[1].loglog(bs,v,color=c,lw=2,label=l,marker='.')
    ax[1].set(xlabel='Cell length b in lattice steps',title='B   Fixed mark on four states')
    for p in ax:
        p.legend(frameon=False,fontsize=8)
        p.spines[['right','top']].set_visible(False)
    fig.savefig('Docs/physics/figures/YMLocalPolarContact.svg',metadata={'Date':None})
    fig.savefig('/tmp/tg166.png',dpi=90)

# Thermal one-step increments on the original period. Test exact weight
# algebra in rationals, then the complete ordered leading products.
from fractions import Fraction as F
for n in range(2,25):
    for k in range(1,25):
        x=F(k,24)
        check((1+x**n)-x-x**(n-1)==(1-x)*(1-x**(n-1)))
        check((1+x**n)*(1-x)**2<=2*(1-x)*(1-x**(n-1)))
for rep in range(60):
    size=11
    h=np.sort(rng.uniform(0,3,size))
    h-=h.min()
    if rep%2: h[1]=0
    b=2+2*(rep%5)
    u,v=1+rep%7,2+rep%3
    N=2*(u+v+2*b)
    p=np.exp(-N*h)
    p/=p.sum()
    O1,O2=[rng.normal(size=(size,size)) for _ in range(2)]
    O1,O2=O1+O1.T,O2+O2.T
    q=filters(h[:,None]-h[None,:])[0]
    def increment(O):
        delta=(p[:,None]*(1-np.exp(h[:,None]-h[None,:]))*O**2).sum()
        filtered=(p[:,None]*(q*O)**2).sum()
        check(filtered<=2*delta+1e-11)
        return sqrt(max(0,2*delta))
    budget=norm(O1)*increment(O2)+norm(O2)*increment(O1)
    contact=comm(q*O1,O2)
    for pad in (u,v):
        d=np.maximum(0,h[None,:]-h[:,None])
        for power in [1,2]:
            alpha=pad+(b/2 if power==1 else 0)
            W=np.exp(-alpha*d)*(-np.expm1(-b*d))**power
            lhs=sqrt((p[:,None]*(contact*W)**2).sum())
            check(lhs<=budget+norm(O1)*norm(O2)/(12*alpha)+1e-11)
print('including thermal increment PASS',count)
