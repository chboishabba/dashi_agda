"""TG169: exact contrast-slot derivative and near-source relative estimate.
Finite algebra and matrix diagnostics; not a continuum Yang--Mills proof.
"""
import itertools as it
import numpy as np
import sympy as s
from scipy.linalg import eigh

exact = numerical = 0

def ck(x):
    global exact
    assert x
    exact += 1


def nc(x, y=0, upper=False):
    global numerical
    if upper:
        assert x <= y + 2e-10*(1+abs(y)), (x,y)
    else:
        assert np.allclose(x,y,rtol=2e-7,atol=2e-10), (x,y)
    numerical += 1


def inner(a,b):
    return s.trace(a.T*b)

# Exact original derivative for a commuting source and independent arbitrary
# linear allocation after commuting the source through the microscopic mark.
for seed in range(1,5):
    K=s.diag(s.Rational(2,3),s.Rational(3,4),s.Rational(seed+4,seed+5))
    H=s.Matrix([[1,seed,2],[seed,0,1],[2,1,-1]])/3
    T=H**2+s.eye(3)/2
    A=s.Matrix([[1,2,0],[2,0,3],[0,3,2]])/5
    C=H*K-K*H
    for b,u,v in it.product((2,4),(1,2),(1,3)):
        n=u+v+2*b; P=[K**i for i in range(n+1)]
        inv=[K**(-i) for i in range(n+1)]
        def terms(p): return [P[p+l]*C*P[n-p-l-1] for l in range(b)]
        def total(xs): return sum(xs,s.zeros(3))
        def direct(p,B,allocated):
            dK=-(B*K+K*B)/2
            dC=-(B*C+C*B)/2 if allocated else H*dK-dK*H
            dp=[s.zeros(3)]
            for i in range(n): dp.append(dp[-1]*K+P[i]*dK)
            return total([dp[p+l]*C*P[n-p-l-1]+P[p+l]*dC*P[n-p-l-1]+P[p+l]*C*dp[n-p-l-1] for l in range(b)])
        def slots(p,B):
            U=terms(p); out=[]
            for j in range(n+1):
                L=total([U[l] for l in range(b) if j<=p+l]); R=total(U)-L
                ck(inner(L,L)+inner(R,R)<=inner(total(U),total(U)))
                w=s.Rational(1,2) if j in (0,n) else 1
                out.append(-w*(P[j]*B*inv[j]*L+R*inv[n-j]*B*P[n-j]))
            return total(out),out
        for p in (u,u+b//2,u+b):
            ck(slots(p,T)[0]==direct(p,T,False))
            ck(slots(p,A)[0]==direct(p,A,True))
            ck(slots(p,A)[0]+slots(p,T-A)[0]==direct(p,T,False))
            # The split is NOT separately the physical variation.
            diff=direct(p,A,False)-direct(p,A,True)
            ck(diff==total([-P[p+l]*((H*A-A*H)*K+K*(H*A-A*H))*P[n-p-l-1]/2 for l in range(b)]))
        U0,U1=terms(u),terms(u+b); Y=total(U0)-total(U1)
        X=total(terms(u+b//2)); M=(total(U0)+total(U1))/2
        ck(inner(M,M)==inner(X,X)+inner(Y,Y)/4)
        _,d0=slots(u,A); _,d1=slots(u+b,A)
        for j in range(n+1):
            la=[l for l in range(b) if j<=u+l]
            ra=[l for l in range(b) if j>u+b+l]
            ca=[l for l in range(b) if u+l<j<=u+b+l]
            yl=total([U0[l]-U1[l] for l in la])+total([U0[l]-U1[l] for l in ca])/2
            yr=total([U0[l]-U1[l] for l in ra])+total([U0[l]-U1[l] for l in ca])/2
            mc=total([U0[l]+U1[l] for l in ca])/2
            ck(yl+yr==Y); ck(inner(yl,yl)+inner(yr,yr)<=inner(Y,Y)); ck(inner(mc,mc)<=inner(M,M))
            left=P[j]*A*inv[j]; right=inv[n-j]*A*P[n-j]
            w=s.Rational(1,2) if j in (0,n) else 1
            ck(d0[j]-d1[j]==-w*(left*yl+yr*right+mc*right-left*mc))
        ck(sum(1 for j in range(n+1) if any(u+l<j<=u+b+l for l in range(b)))==2*b-1)
        D=inner(X,X); E=inner(Y,Y); r=E/D
        dx=slots(u+b//2,A)[0]; dy=slots(u,A)[0]-slots(u+b,A)[0]
        dx2=slots(u+b//2,A+3*s.eye(3))[0]; dy2=slots(u,A+3*s.eye(3))[0]-slots(u+b,A+3*s.eye(3))[0]
        ck(inner(Y,dy)-r*inner(X,dx)==inner(Y,dy2)-r*inner(X,dx2))
        # The block-diagonal source has an explicit occupation/contrast drift.
        B=s.diag(1,-2,3); dX=slots(u+b//2,B)[0]; dY=slots(u,B)[0]-slots(u+b,B)[0]
        for i,j in it.product(range(3),repeat=2):
            vals=[z[i,j] for z in terms(u+b//2)]
            if not X[i,j]: continue
            ell=sum(l*z for l,z in enumerate(vals))/X[i,j]
            f=(u+b//2+ell+s.Rational(1,2))*B[i,i]+(n-u-b//2-ell-s.Rational(1,2))*B[j,j]
            ck(dX[i,j]==-f*X[i,j]); ck(dY[i,j]==-f*Y[i,j]+b*(B[i,i]-B[j,j])*M[i,j])

# Numerical smooth relative-energy source estimates, including tiny D.
def norm(A): return np.linalg.norm(A)
def op(A): return np.linalg.norm(A,2)

def response(K,H,T,b,u,v,nu):
    lam,V=eigh(K); h=-np.log(lam); H=V.T@H@V; T=V.T@T@V
    w=h[:,None]-h[None,:]; n=u+v+2*b
    C=(lam[None,:]-lam[:,None])*H
    P=np.array([lam**i for i in range(n+1)])
    A=np.exp(-(w/nu)**2)*T
    M0=op(T)*np.exp((n*nu)**2/4)
    B=[np.exp(-j*w)*A for j in range(n+1)]
    for z in B: nc(op(z),M0,True)
    def terms(p): return np.array([P[p+l,:,None]*C*P[n-p-l-1,None,:] for l in range(b)])
    def derive(p):
        U=terms(p); tot=U.sum(0); d=np.zeros_like(C)
        for j in range(n+1):
            L=U[np.arange(b)+p>=j].sum(0); R=tot-L
            d-=(.5 if j in (0,n) else 1)*(B[j]@L+R@B[n-j].T)
        return tot,d
    X,dX=derive(u+b//2); U,dU=derive(u); V,dV=derive(u+b)
    Y=U-V; dY=dU-dV; D=norm(X)**2; E=norm(Y)**2; r=E/D
    dr=2*(np.vdot(Y,dY).real-r*np.vdot(X,dX).real)/D
    nc(norm(dX),np.sqrt(2)*n*M0*norm(X),True)
    nc(norm(dY),np.sqrt(2)*n*M0*norm(Y)+2*(2*b-1)*M0*np.sqrt(D+E/4),True)
    nc(abs(dr),M0*(4*np.sqrt(2)*n*r+4*(2*b-1)*np.sqrt(r*(1+r/4))),True)
    return r,dr

rng=np.random.default_rng(169)
for i in range(12):
    dim=5; U,_=np.linalg.qr(rng.normal(size=(dim,dim)))
    H=np.diag(rng.uniform(-1,1,dim)); T=np.diag(rng.uniform(-1,1,dim))
    for scale in (.01,.3):
        K=(U*np.exp(-scale*np.arange(dim)))@U.T
        for b,u,v in ((2,1,1),(4,2,3),(8,8,4)):
            n=u+v+2*b
            for k in (.2,1.,2.): response(K,H,T,b,u,v,k/n)

# A pure diagonal occupation obstruction, made entrywise positive without
# changing the commuting configuration-space mark and source.
V=np.kron(np.eye(2),np.array([[1.,1.],[1.,-1.]])/np.sqrt(2))
H=np.diag([1.,-1.,1.,-1.]); T=np.diag([0.,0.,1.,1.]); results=[]
for b in (8,16,32,64,128):
    K=(V*np.exp(-np.array([0.,1.,0.,2.])/b**2))@V.T + np.ones((4,4))/b**10
    nc(-K.min(),0,True)
    r,dr=response(K,H,T,b,b,b,1/(4*b))
    r2,dr2=response(K,H,np.eye(4)-T,b,b,b,1/(4*b))
    nc(r,r2); nc(dr,-dr2); nc(-dr2,0,True)
    results.append((b,b*b*r,b*dr,dr/(b*r)))
b,r,d,logd=results[-1]
nc(abs(r-17/5),.08,True); nc(abs(d+96/25),.08,True); nc(abs(logd+96/85),.08,True)
print('Diagonal occupation control (b, b²r, b rprime, rprime/(b r)):',results)
print(f'{exact} exact rational assertions, {numerical} numerical diagnostics PASS')
