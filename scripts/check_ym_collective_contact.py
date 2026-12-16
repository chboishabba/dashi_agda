"""TG168: original-polar collective contact and smooth bulk transport.
Exact finite algebra and numerical matrix diagnostics, not a continuum proof.
"""
import itertools as it
from fractions import Fraction as F
import numpy as np
import sympy as s
from scipy.linalg import eigh, expm

exact = numerical = 0
def ck(ok):
    global exact
    assert ok
    exact += 1

def nc(a,b=0,upper=False):
    global numerical
    if upper:
        assert a <= b + 2e-10*(1+abs(b)), (a,b)
    else:
        assert np.allclose(a,b,rtol=3e-7,atol=2e-10), (a,b)
    numerical += 1

# Exact bulk / contact reallocation, including the electric sign.
w,m,e,d,t,p=s.symbols('w m e d t p', real=True)
chi=1-w*w*d
ck(s.expand(t-p+w*w*(m*t+e*p)-chi*(t-p)-w*w*((m+d)*t+(e-d)*p))==0)
# All pad allocations use the original period, and the interpolation
# exponents sum to the correct trace power with no second Z.
for b in range(2,17,2):
    for u,v in it.product(range(1,13),repeat=2):
        N=2*(u+v+2*b)
        for a,z in [(u+b//2,v+3*b//2),(u+3*b//2,v+b//2),(u,v+2*b),(u+b,v+b),(u+2*b,v)]:
            ck(a+z==N//2)
            ck(F(a,N)+F(z,N)==F(1,2))
            n=1
            while 2*n*min(a,z)<N: n*=2
            for k in (a,z):
                th=(F(2*n*k,N)-1)/(n-1)
                ck(0<=th<=1)
                ck(th/2+(1-th)/(2*n)==F(k,N))
# Dyadic folding (positive state W and skew operator A need not commute).
for i in range(1,13):
    R=s.Matrix([[i+2,1,0],[1,i+3,1],[0,1,i+4]])/s.Integer(i+5)
    A=s.Matrix([[0,i,-2],[-i,0,1],[2,-1,0]])/s.Integer(i+1)
    B=A*A.T
    for n in (2,4,8):
        W=R**n
        ck(s.trace((R*B)**n)<=s.trace(W*B**n))
# Local shift path domination, including intermediate label shifts.
for beta,j,n in it.product((1,2,5,13),range(1,9),(1,2,4)):
    xs=[F(2*(j+k+n+2),beta) for k in range(4)]
    Q=np.prod([1+x for x in xs])
    for shifts in it.product((-1,1),repeat=4):
        for step in range(n):
            us=[1+F(2*(j+k+step+2),beta) for k in range(4)]
            z=np.prod([x**sgn for x,sgn in zip(us,shifts)])
            ck(z+1/z-2<=(Q-1)**2)
    mon=[np.prod([xs[k] for k in range(4) if mask>>k&1]) for mask in range(1,16)]
    ck((Q-1)**(2*n)<=15**(2*n-1)*sum(x**(2*n) for x in mon))

# Product electric matrices with commuting multiplication M,T,H.
I=np.eye(2); X=np.array([[0.,1.],[1.,0.]])
def kron(xs):
    ans=xs[0]
    for x in xs[1:]: ans=np.kron(ans,x)
    return ans
O=[np.eye(8)-kron([X if j in S else I for j in range(3)])/2 for S in [(0,), (0,1), (2,), (1,2)]]
def norm(A,r): return np.linalg.norm(np.linalg.svd(A,compute_uv=False),ord=r)
def functions(w,nu):
    z=w/2
    g=np.ones_like(w); m=np.full_like(w,1/12); e=np.full_like(w,1/24)
    nz=np.abs(w)>1e-5
    g[nz]=z[nz]/np.sinh(z[nz])
    m[nz]=(z[nz]/np.tanh(z[nz])-1)/w[nz]**2
    e[nz]=(1-g[nz])/w[nz]**2
    d=np.full_like(w,1/nu**2)
    nz2=w!=0
    d[nz2]=-np.expm1(-(w[nz2]/nu)**2)/w[nz2]**2
    return m,e,g,d,np.exp(-(w/nu)**2)

def gram(K,H,u,v,b):
    N=2*(u+v+2*b); Z=np.trace(np.linalg.matrix_power(K,N))
    powers=[np.linalg.matrix_power(K,i) for i in range(N+1)]
    A=powers[u+b//2]@(H@powers[b]-powers[b]@H)@powers[v+b//2]/np.sqrt(Z)
    B=powers[u]@(H@powers[2*b]+powers[2*b]@H-2*powers[b]@H@powers[b])@powers[v]/np.sqrt(Z)
    return A,B,Z

def dgram(K,H,dK,dH,u,v,b):
    N=2*(u+v+2*b); Z=np.trace(np.linalg.matrix_power(K,N))
    powers=[np.linalg.matrix_power(K,i) for i in range(N+1)]
    deriv=[np.zeros_like(K)]
    for k in range(1,N+1): deriv.append(deriv[-1]@K+powers[k-1]@dK)
    z=np.trace(deriv[N]); A,B,_=gram(K,H,u,v,b)
    def term(a,d): return (deriv[a]@H@powers[d]+powers[a]@dH@powers[d]+powers[a]@H@deriv[d])/np.sqrt(Z)
    dA=term(u+b//2,v+3*b//2)-term(u+3*b//2,v+b//2)-A*z/(2*Z)
    dB=term(u,v+2*b)+term(u+2*b,v)-2*term(u+b,v+b)-B*z/(2*Z)
    return 2*np.vdot(A,dA).real,2*np.vdot(B,dB).real

rng=np.random.default_rng(168)
for trial in range(12):
    Croot=kron([np.diag([1.,.62+.024*(trial+j)]) for j in range(3)])
    C=Croot@Croot; inv=np.linalg.inv(Croot)
    M=expm(-.17*sum((o for o in O),np.zeros((8,8))))
    K=M@C@M
    la,V=eigh(K); h=-np.log(la); w=h[:,None]-h[None,:]
    U=Croot@M@(V/np.sqrt(la))@V.T
    coeff=rng.integers(-3,4,4); T=sum((c*o for c,o in zip(coeff,O)),np.zeros_like(K)); H=O[1]+.23*O[2]
    P=U.T@np.diag(np.linspace(0,.8,8))@U
    Am=Croot@T@inv-inv@T@Croot
    Ae=np.linalg.solve(M,np.diag(np.linspace(0,.8,8))@M)-M@np.diag(np.linspace(0,.8,8))@np.linalg.inv(M)
    At=V.T@U.T@Am@U@V; tt=V.T@T@V; pp=V.T@P@V; hh=V.T@H@V; ae=V.T@Ae@V
    nc(U.T@U,np.eye(8)); nc(At,-2*np.sinh(w/2)*tt)
    for nu in (.25,1.,2.):
        m,e,g,d,chi=functions(w,nu)
        Qm=-(m+d)*g*At; Qe=(e-d)*g*ae
        nc(Qm,(m+d)*w*tt); nc(Qe,(e-d)*w*pp)
        nc(Qm+Qm.T); nc(Qe+Qe.T)
        filt=(m+d)*g
        nc(-np.linalg.eigvalsh(filt)[0],1e-9,True)
        for u,v,b in ((1,1,2),(1,3,2),(4,2,4),(6,7,2)):
            N=2*(u+v+2*b); Z=np.sum(la**N); rho=la**N/Z
            # Same-period weighted Schatten interpolation, no absolute T cap.
            A2=norm(rho[:,None]**.5*At,2)
            mass=1/12+1/nu**2
            nc(norm(rho[:,None]**.5*Qm,2),mass*A2,True)
            local16=sum(abs(c)*norm(rho[:,None]**(1/16)*(V.T@U.T@(Croot@o@inv-inv@o@Croot)@U@V),16) for c,o in zip(coeff,O))
            for a,z in ((u+b//2,v+3*b//2),(u+3*b//2,v+b//2),(u,v+2*b),(u+b,v+b),(u+2*b,v)):
                def cap(p):
                    r=N/p
                    # extremely unequal pad needs a larger fixed endpoint
                    R=16 if r<=16 else 32
                    while R<r:R*=2
                    high=local16 if R==16 else sum(abs(c)*norm(rho[:,None]**(1/R)*(V.T@U.T@(Croot@o@inv-inv@o@Croot)@U@V),R) for c,o in zip(coeff,O))
                    theta=(R/r-1)/(R/2-1)
                    B=(A2**theta)*(high**(1-theta))
                    nc(norm(rho[:,None]**(1/r)*At,r),B,True)
                    nc(norm(rho[:,None]**(1/r)*Qm,r),mass*B,True)
                    return mass*B
                B=norm(hh,np.inf)
                ca,cz=cap(a),cap(z)
                Vc=la[:,None]**a*(Qm@hh-hh@Qm)*la[None,:]**z/np.sqrt(Z)
                nc(np.linalg.norm(Vc),(ca+cz)*B,True)
                def markcap(p):
                    r=N/p; R=2
                    while R<r: R*=2
                    eH,vH=eigh(hh); moment=np.sum((rho[:,None]*vH**2)*abs(eH)**R)**(1/R)
                    nc(norm(rho[:,None]**(1/r)*hh,r),moment,True)
                    return moment
                ha,hz=markcap(a),markcap(z)
                nc(np.linalg.norm(Vc),ca*hz+ha*cz,True)
            # Joint bulk/contact: Duhamel of near S plus a single commutator.
            for elec in (0,1):
                S=tt-elec*pp; Q=Qm+elec*Qe
                direct=-(la[:,None]+la[None,:])*tt/2+elec*np.sqrt(la[:,None]*la[None,:])*pp
                Sn=chi*S
                dd=h[:,None]-h[None,:]
                div=np.sqrt(la[:,None]*la[None,:])/g
                bulk=-div*Sn  # divided difference of exp(-L)
                # Correct divided difference: 2 sinh(w/2)/w = 1/g.
                nc(direct,bulk+(la[:,None]-la[None,:])*Q)
                A,Y,_=gram(np.diag(la),hh,u,v,b); D=np.linalg.norm(A)**2; E=np.linalg.norm(Y)**2
                dD,dE=dgram(np.diag(la),hh,direct,np.zeros_like(hh),u,v,b)
                bD,bE=dgram(np.diag(la),hh,bulk,Q@hh-hh@Q,u,v,b)
                nc(dD,bD); nc(dE,bE); nc(dE-(E/D)*dD,bE-(E/D)*bD)
                # Near physical pair factors; use central placement for both.
                Hc=Q@hh-hh@Q
                Ac,Yc,_=gram(np.diag(la),Hc,u,v,b)
                Vc=la[:,None]**(u+b)*Hc*la[None,:]**(v+b)/np.sqrt(Z)
                nc(Ac,2*np.sinh(b*w/2)*Vc); nc(Yc,4*np.sinh(b*w/2)**2*Vc)
                near=np.abs(b*w)<=.7
                nc(np.linalg.norm(Ac[near]),2*np.sinh(.35)*np.linalg.norm(Vc),True)
                nc(np.linalg.norm(Yc[near]),4*np.sinh(.35)**2*np.linalg.norm(Vc),True)
# Replay TG166's fixed-mark slow family. Finite matrix comparison only.
V=np.column_stack([np.array([1.,1.,1.,1.])/2,np.array([1.,1.,-1.,-1.])/2,
                   np.array([0.,0.,1.,-1.])/np.sqrt(2),np.array([1.,-1.,0.,0.])/np.sqrt(2)])
H=np.diag([1.,-1.,0.,0.]); T=np.eye(4)+H
z=np.eye(4); aa=(z[:,0]+z[:,1])/np.sqrt(2); ww=aa/2+z[:,2]
R0=np.outer(z[:,3],ww)-np.outer(ww,z[:,3])
slow=[]
for b in (8,16,32,64,128):
    h=np.array([0.,1/b**2,2/b**2,1.]); la=np.exp(-h); U=V@expm(R0/b**4)
    K=(U*la)@U.T; nc(-K.min(),0.,True)
    hh=U.T@H@U; tt=U.T@T@U; w=h[:,None]-h[None,:]
    A,Y,_=gram(np.diag(la),hh,b,b,b); D=np.linalg.norm(A)**2; E=np.linalg.norm(Y)**2; r=E/D
    # Derivative in the original basis at fixed parameter (no inverse gaps).
    direct=-(la[:,None]+la[None,:])*tt/2
    dD,dE=dgram(np.diag(la),hh,direct,np.zeros_like(hh),b,b,b)
    derivative=(dE-r*dD)/D
    for nu in (.25,1.,2.):
        m,e,g,d,chi=functions(w,nu)
        Q=(m+d)*w*tt; bulk=-np.sqrt(la[:,None]*la[None,:])/g*chi*tt
        bD,bE=dgram(np.diag(la),hh,bulk,Q@hh-hh@Q,b,b,b)
        nc((bE-r*bD)/D,derivative)
    slow.append((b,b**10*D,b*b*r,derivative/b**2))
# Same asymptotics as TG166; no uniform relative derivative from the absolute bound.
b,d,r,k=slow[-1]; q=.5/np.tanh(.5)-1
nc(abs(d-11/6),.07,True); nc(abs(r-35/11),.07,True)
nc(abs(k-(96/121)*(q+1)),.07,True)
print('TG166 replay (b, b^10 D, b^2 E/D, derivative/b^2):',slow)
print(f'{exact} exact assertions, {numerical} numerical matrix diagnostics PASS')
