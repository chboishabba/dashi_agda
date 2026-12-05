"""W11: analytic timelike vacuum trace range, subsidiary and smooth refusal.
Local Gaussian-normal vacuum proof in roadmap. No physical interior trace
existence or smooth causal exterior matching is asserted.
"""
import sympy as s


def zero(v):
    if isinstance(v,s.MatrixBase):
        assert v.applyfunc(lambda x:s.factor(s.cancel(x)))==s.zeros(*v.shape),v
    else:
        assert s.factor(s.cancel(v))==0,v


def normal_geometry():
    # Independent Christoffel/Ricci evaluation for a nontrivial Gaussian
    # metric with tangential dependence, tilt and all normal derivatives.
    n,t,x,y=s.symbols('n t x y',real=True); coords=(n,t,x,y)
    h=s.Matrix([[-2-n/5-x/7,t/11+n/13,0],
                [t/11+n/13,3+n*n/7+y/17,n/19+x/23],
                [0,n/19+x/23,4+n*t/29]])
    # Evaluate at one point using full first/second jets (no giant inverse).
    pt={n:0,t:0,x:0,y:0}; g=s.diag(1,1,1,1);g[1:,1:]=h
    g0=g.subs(pt); gi=g0.inv(); dg=[g.diff(q).subs(pt) for q in coords]
    ddg=[[g.diff(q,r).subs(pt) for r in coords] for q in coords]
    dgi=[-gi*a*gi for a in dg]
    def C(a,b,c):return dg[b][a,c]+dg[c][a,b]-dg[a][b,c]
    def dC(k,a,b,c):return ddg[k][b][a,c]+ddg[k][c][a,b]-ddg[k][a][b,c]
    G=lambda a,b,c:sum(gi[a,i]*C(i,b,c) for i in range(4))/2
    dG=lambda k,a,b,c:sum(dgi[k][a,i]*C(i,b,c)+gi[a,i]*dC(k,i,b,c) for i in range(4))/2
    Ric=s.Matrix(4,4,lambda b,c:sum(dG(a,a,b,c)-dG(c,a,b,a)+sum(G(a,a,e)*G(e,b,c)-G(a,c,e)*G(e,b,a) for e in range(4)) for a in range(4)))
    H=h.subs(pt); I=H.inv(); K=dg[0][1:,1:]/2; Kn=ddg[0][0][1:,1:]/2
    tau=s.trace(I*K); k2=s.trace(I*K*I*K)
    # Intrinsic Ricci removes all normal Christoffel indices.
    Rh=s.Matrix(3,3,lambda b,c:sum(dG(a,a,b+1,c+1)-dG(c+1,a,b+1,a)+sum(G(a,a,e)*G(e,b+1,c+1)-G(a,c+1,e)*G(e,b+1,a) for e in range(1,4)) for a in range(1,4)))
    zero(Ric[1:,1:]-Rh+Kn+tau*K-2*K*I*K)
    zero(Ric[0,0]+s.trace(I*Kn)-k2)
    Einst=Ric-g0*s.trace(gi*Ric)/2
    zero(Einst[0,0]-(tau*tau-k2-s.trace(I*Rh))/2)
    # Compute Codazzi divergence of K^a_b using tangential jets.
    M=I*K
    for b in range(3):
        dM=[-I*dg[a+1][1:,1:]*I*K+I*ddg[a+1][0][1:,1:]/2 for a in range(3)]
        div=sum(dM[a][a,b]+sum(G(a+1,a+1,e+1)*M[e,b]-G(e+1,a+1,b+1)*M[a,e] for e in range(3)) for a in range(3))
        zero(Ric[0,b+1]-div+s.trace(dM[b]))
    print('PASS independent full Gaussian Ricci, Gauss and Codazzi identities')


def subsidiary():
    # Ric_ab=0 -> G_ab=-h_ab C, G_nn=C, G_na=C_a.
    h=s.diag(-2,3,5); I=h.inv()
    K=s.Matrix([[1,2,0],[2,3,1],[0,1,4]])/7; M=I*K; tau=s.trace(M)
    C=s.symbols('C'); v=s.Matrix(s.symbols('v:3'))
    # In the normal divergence the two connection terms add, tangential
    # mixed normal/tangent terms cancel. Intrinsic divergence kept separate.
    zero(tau*C-s.trace(M*(-C*s.eye(3)))-2*tau*C)
    zero(K*I*v-M.T*v)
    # Boundary canonical jump reverse, arbitrary common Lorentzian h.
    R=I*K*I-s.trace(I*K)*I
    zero(h*R*h-s.trace(h*R)*h/2-K)
    # Same induced metric and K determine normal second derivative by vacuum.
    print('PASS homogeneous normal subsidiary and canonical trace reverse')


def refusal():
    # Flat timelike normal analytic Cauchy inverse is not a Sobolev
    # continuation operator: static tangential Fourier modes grow cosh(kn).
    n,x,t,k=s.symbols('n x t k',real=True)
    u=s.cosh(k*n)*s.cos(k*x)
    zero(s.diff(u,n,2)+s.diff(u,x,2)-s.diff(u,t,2))
    zero(u.subs(n,0)-s.cos(k*x));zero(s.diff(u,n).subs(n,0))
    assert s.diff(u,x,2)!=0
    # Laplace/Fourier decaying branch: normal derivative = -root*trace.
    sigma,kap,mu=s.symbols('sigma kap mu',positive=True)
    e=s.exp(-mu*n)
    zero((s.diff(e,n,2)-(sigma**2+kap**2)*e)/e-(mu**2-sigma**2-kap**2))
    zero(s.diff(e,n).subs(n,0)+mu)
    assert s.limit(1/mu,mu,0,dir='+')==s.oo
    print('PASS sideways high-frequency obstruction and causal exterior range relation')


if __name__=='__main__':
    normal_geometry(); subsidiary(); refusal()
