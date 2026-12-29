"""Finite exact and floating diagnostics for the P.408 packet return.
No Wilson ensemble or continuum gap is inferred from these fixtures.
"""
import sympy as S
import numpy as np
from itertools import product

Q=S.Rational
exact=0
for scale,eps,m in product([Q(1),Q(1,10**12),Q(1,10**30)], [Q(1,100),Q(1,40),Q(1,20)], range(1,7)):
    z0=scale/4
    roots=[Q(1,2)*(1-eps),Q(1,2)*(1+eps),Q(1,8),Q(9,10)]
    z=[scale*t*t for t in roots]
    V=S.Matrix([[Q(3,5),0,-Q(4,5),0],[0,Q(3,5),0,-Q(4,5)],[Q(4,5),0,Q(3,5),0],[0,Q(4,5),0,Q(3,5)]])
    G=V*S.diag(*z)*V.T; A=G[:2,:2]; C=G[2:,2:]; B=G[2:,:2]
    W=V[:,:2]; X=W[:2,:]; Y=W[2:,:]; T=z0*S.eye(2)-S.diag(*z[:2]); R=(z0*S.eye(2)-C).inv()
    eta=max(abs(t/z0) for t in T.diagonal()); g=min(abs(c/z0-1) for c in C.diagonal())
    assert eta<g; exact+=1
    Ym=sum((R**(k+1)*B*X*T**k for k in range(m)),S.zeros(2))
    E=R**m*Y*T**m
    assert Y-Ym==E; exact+=1
    assert A*X+B.T*Ym-X*S.diag(*z[:2])==-B.T*E; exact+=1
    Wm=X.col_join(Ym); Efull=S.zeros(2).col_join(E)
    assert Wm==W-Efull; exact+=1
    # Relative G-metric squared column norm, exact even for tiny z.
    for j in range(2):
        ej=Efull[:,j]; yj=Y[:,j]
        assert (ej.T*G*ej)[0]/z[j] <= (eta/g)**(2*m)*(1+g)/(1-eta)*(yj.T*yj)[0]; exact+=1
        rj=B.T*E[:,j]; assert (rj.T*A.inv()*rj)[0]/z[j] <= (ej.T*G*ej)[0]/z[j]; exact+=1
    # Full signed mark and metric, not independent products of return pieces.
    H=S.Matrix([[1,2,0,1],[2,-1,1,0],[0,1,2,-1],[1,0,-1,0]])
    # common sqrt(scale) cancels in physical normalized mark
    Ghalf=V*S.diag(*roots)*V.T
    Bmark=Ghalf*H*Ghalf
    inv=S.diag(*[1/t for t in roots[:2]])
    M=inv*W.T*Bmark*W*inv; Mm=inv*Wm.T*Bmark*Wm*inv
    assert M==W.T*H*W; exact+=1
    assert M-Mm==inv*(Efull.T*Bmark*W+W.T*Bmark*Efull-Efull.T*Bmark*Efull)*inv; exact+=1
    assert Wm.T*Wm==S.eye(2)-W.T*Efull-Efull.T*W+Efull.T*Efull; exact+=1

rng=np.random.default_rng(176); numeric=0
for trial in range(120):
    n=12; V,_=np.linalg.qr(rng.normal(size=(n,n)))
    scale=10.**(-rng.integers(0,25)); z=np.exp(rng.uniform(-4,0,n))*scale
    z[:3]=scale*.4*np.array([.995,1.,1.005]); G=(V*z)@V.T
    P=5; c,J=np.linalg.eigh(G[P:,P:]); z0=.4*scale; g=.12
    far=np.abs(c-z0)>=g*z0; Qf=np.vstack([np.zeros((P,sum(far))),J[:,far]])
    R=1/(z0-c[far]); W=V[:,:3]; Y=Qf.T@W; T=z0-z[:3]
    X=W-Qf@Y; B=Qf.T@G@X; H=rng.normal(size=(n,n)); H=(H+H.T)/2; F=np.linalg.norm(H,2)
    Ghalf=(V*np.sqrt(z))@V.T; inv=np.diag(1/np.sqrt(z[:3])); eta=max(abs(T))/z0
    for m in [1,2,4,6]:
        Ym=sum(((R**(k+1))[:,None]*B*T**k for k in range(m)),np.zeros_like(Y))
        Wm=X+Qf@Ym; E=Qf@((R**m)[:,None]*Y*T**m)
        assert np.linalg.norm(W-Wm-E)<1e-11; numeric+=1
        bound=(eta/g)**m*np.sqrt((1+g)/(1-eta)); Em=Ghalf@E@inv
        assert np.linalg.norm(Em,2)<=bound+1e-12; numeric+=1
        M=W.T@H@W; Wmn=Ghalf@Wm@inv; Mm=Wmn.T@H@Wmn
        assert np.linalg.norm(M-Mm,2)<=F*bound*(2+bound)+1e-11; numeric+=1
        # Both unequal pads and original period; mask only near pairs.
        for u,v,b in [(1,3,2),(4,1,4)]:
            L=u+v+2*b; p=(z/scale)**(2*L); p=p/p.sum(); w=z[:3]/z0
            logratio=np.log(w[:,None]/w[None,:]); nu=max(abs(logratio).ravel())
            s=4*np.sinh(b*logratio/2)**2
            weights=s*np.exp((u-v)*logratio)*np.sqrt(p[:3,None]*p[None,:3])
            observed=np.sum(weights*abs(M-Mm)**2)
            cap=4*np.sinh(b*nu/2)**2*np.exp(abs(u-v)*nu)*F**2*bound**2*(2+bound)**2*p[:3].sum()
            assert observed<=cap+1e-15; numeric+=1
# Exact offset reopening on a rational circular unit grid; interval width 1.
for d in range(1,32):
    for origin in range(32):
        missed=sum((origin+s)//32 != (origin+s+d)//32 for s in range(32))
        assert missed==d; exact+=1
print(f'PASS {exact} exact rational assertions; {numeric} numerical checks')
