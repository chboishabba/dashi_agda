"""BR356–359: reversible coordinate tangent and curl-compatible damping.
Fixed metric and frozen background; not full coupled evolution."""
import argparse
import numpy as np
import sympy as s
from check_hopf369_br312_conformal_adm_sbp import sbp,derivative,curl
from check_hopf369_br318_local_curl_boundary import adjoint_curl
from check_hopf369_br340_343_stiff_pencil import boost,tensor_jac,matrices

def mv(A,x):return np.einsum('...ij,...j->...i',A,x)
def div(D,x):return sum(derivative(x[...,i],D,i) for i in range(3))

def chart(g,U,C):
    import check_hopf369_br283_284_g4_coupled as d
    from check_hopf369_br230_233_dynamic_cut import primitive
    h,M,beta,alpha,r=d.adm(g)
    j=U[1:4]/r;rho=(-U[0]/r+beta@j)/alpha
    B=M@(U[4:]/r)
    q,v,B,p=primitive(np.r_[rho,np.linalg.solve(M.T,j),B[1:]],B[0],C)
    J=np.zeros((4,4));J[0,1:]=B;J[1:,0]=-B
    J[1:,1:]=np.outer(v,B)-np.outer(B,v)
    Li=boost(-v);Br=(Li@J@Li.T)[0,1:]
    E=np.zeros((4,4));E[0,0]=1/alpha
    E[1:,0]=-beta/alpha;E[1:,1:]=np.linalg.inv(M)
    L=E@boost(v)
    assert np.max(abs(L.T@g@L-np.diag([-1.,1.,1.,1.])))<1e-10
    w=q*(1-v@v)
    T,J=tensor_jac(w,Br,p,C)
    den=alpha*r
    Tco=np.einsum('im,amn,jn->aij',L,T,L)
    Jco=den*np.einsum('im,amn,jn->aij',L,J,L)
    P=den*Tco@g
    Q=np.concatenate((P[:,0,:],Jco[:,0,1:]),axis=1).T
    assert np.linalg.svd(Q,compute_uv=False)[-1]>1e-9
    A=np.einsum('ma,abc->mbc',L,matrices(w,Br))
    assert np.linalg.eigvalsh(A[0]).min()>0
    return Q,Jco,P,A,L,Br,p

def physical_state(g,L,B,p,C,z):
    v=z[1:4];b=B+z[4:];pp=p+z[0]
    T=np.zeros((4,4));T[0,0]=pp+C+b@b/2
    T[1:,1:]=(pp+b@b/2)*np.eye(3)-np.outer(b,b)
    J=np.zeros((4,4));J[0,1:]=b;J[1:,0]=-b
    H=L@boost(v);den=np.sqrt(-np.linalg.det(g))
    return den*(H@T@H.T)@g,den*H@J@H.T

def source(n):
    import check_hopf369_br283_284_g4_coupled as d
    g,_,U,dx=d.initial(n)
    T,_,F,den,_=d.matter(g,U)
    D,h=sbp(n,dx);W=np.einsum('i,j,k->ijk',h,h,h)
    Q=np.empty(g.shape[:3]+(7,7));A=np.empty_like(Q)
    rng=np.random.default_rng(356);worst=0.;baseline=0.
    for ix in np.ndindex(g.shape[:3]):
        q,J,P,aa,L,B,p=chart(g[ix],U[ix],d.C)
        Q[ix]=q;A[ix]=aa[0]
        z=rng.normal(size=7);e=1e-5
        P0,J0=physical_state(g[ix],L,B,p,d.C,np.zeros(7))
        expected=np.concatenate((U[ix][:4][None,:],F[ix][:,:4]),axis=0)
        baseline=max(baseline,float(np.max(abs(P0-expected))),float(np.max(abs(J0[0,1:]-U[ix][4:]))))
        Pp,Jp=physical_state(g[ix],L,B,p,d.C,e*z)
        Pm,Jm=physical_state(g[ix],L,B,p,d.C,-e*z)
        err=max(np.max(abs((Pp-Pm)/(2*e)-np.einsum('a,aij->ij',z,P))),
                np.max(abs((Jp-Jm)/(2*e)-np.einsum('a,aij->ij',z,J))))
        worst=max(worst,float(err));assert err<2e-7
        u=np.r_[Pp[0],Jp[0,1:]]
        _,_,FF,_,_=d.matter(g[ix][None,None,None],u[None,None,None])
        assert np.max(abs(FF[0,0,0,:,:4]-Pp[1:]))<2e-8
        assert np.max(abs(FF[0,0,0,:,4:]-Jp[1:,1:]))<2e-8
    assert baseline<2e-9
    print('BR356 original tensor tangent',n,'baseline',baseline,'FD residual',worst,flush=True)
    Qi=np.linalg.inv(Q);G=Qi.swapaxes(-1,-2)@A@Qi
    y=rng.normal(size=Q.shape[:-1])*.01
    cov=W[...,None]*mv(G,y)
    mask=np.zeros(y.shape[:3],bool)
    for i in range(3):
        sl=[slice(None)]*3;sl[i]=0;mask[tuple(sl)]=True
        sl[i]=-1;mask[tuple(sl)]=True
    e=mask[...,None]*adjoint_curl(cov[...,4:],D)
    dy=np.zeros_like(y);dy[...,4:]=-curl(e,D)
    diss=float(np.sum(e*e));assert diss>0
    assert abs(np.sum(cov*dy)+diss)<1e-10
    assert np.max(abs(div(D,dy[...,4:])))<1e-10
    dz=mv(Qi,dy)
    assert np.max(abs(mv(Q,dz)-dy))<1e-10
    assert abs(np.sum(W[...,None]*mv(Qi,y)*mv(A,dz))+diss)<1e-10
    print('BR357 coordinate Gauss-compatible damping',diss,flush=True)

def metric():
    t=s.symbols('t');g=s.diag(-2,3,4,5)
    H=s.Matrix([[1,2,0,1],[2,0,3,0],[0,3,-1,2],[1,0,2,1]])
    I=g.inv();dI=-I*H*I
    assert H*I+g*dI==s.zeros(4)
    assert s.diff((g+t*H).det(),t).subs(t,0)==g.det()*s.trace(I*H)
    J=s.zeros(4);J[0,1]=2;J[1,0]=-2;J[2,3]=3;J[3,2]=-3
    L=s.Matrix(4,4,s.symbols('l:16'))
    dJ=L*J+J*L.T+s.trace(I*H)*J/2
    assert dJ+dJ.T==s.zeros(4)
    print('BR358 inverse density antisymmetric tangent PASS',flush=True)

def wave():
    n=s.Matrix(s.symbols('n:3',real=True))
    Q=s.zeros(5);Q[1,2:5]=-n.T;Q[2:5,1]=-n
    assert Q==Q.T
    poly=Q.charpoly();lam=poly.gen
    assert s.expand(poly.as_expr()-lam**3*(lam**2-n.dot(n)))==0
    print('BR359 harmonic metric wave principal cone PASS',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--part',choices=('source','metric','wave'),required=True)
    p.add_argument('--n',type=int,default=5);a=p.parse_args()
    if a.part=='source':source(a.n)
    elif a.part=='metric':metric()
    else:wave()
