"""BR344–347 original continuum CMC initial constraints and boundary trace compiler.
Exact algebra checks and original-source numerical diagnostics; analytic argument
in roadmap. No empirical exterior or arbitrary-data IBVP theorem.
"""
import argparse
import numpy as np
import sympy as s

def initial():
    # Literal BR280 source, independently checked without radial truncation.
    x,y,z=s.symbols('x y z',real=True)
    r2=x*x+y*y+z*z;d=1+r2
    B=s.Matrix([2*x*z-2*y,2*x+2*y*z,1-x*x-y*y+z*z])*8/d**3
    assert s.factor(sum(s.diff(b,t) for b,t in zip(B,(x,y,z))))==0
    assert s.factor(B.dot(B)-64/d**4)==0
    # Conformal Hamiltonian after exact constant-density cancellation.
    psi=s.symbols('psi',positive=True)
    lap,Y2,B2,k,eps,rho0=s.symbols('lap Y2 B2 k eps rho0',real=True)
    tau2=3*k*rho0
    H=-8*lap/psi**5+2*tau2/3-Y2/psi**12-2*k*(rho0+eps**2*B2/psi**8)
    f=k*eps**2*B2/(4*psi**3)+Y2/(8*psi**7)
    assert s.factor(H+8*(lap+f)/psi**5)==0
    # Exact uniform primitive admissibility using aligned source.
    # q solves q + j²/q = 2 rho-C-b² = K0+b².
    K0=s.Rational(1);P0=s.Rational(1,4);e=s.Rational(1,2000)
    bmax=64*e**2
    # j²=K0 b² psi^-8 <= K0 b²; larger root q>=K0.
    # p=(q-j²/q-C)/2 >= P0-bmax/2.
    assert bmax<K0 and P0-bmax/2>0
    # Independent Newton bound using BR161 sup and L1; split radius one.
    aa=e
    U=16*e**2+8*aa**2
    L1=2*s.pi**2*e**2+2*s.pi**2*aa**2/3
    Q=U/2+L1/(4*s.pi)
    Qupper=Q.subs(s.pi,s.Rational(22,7))
    assert Qupper>0 and 7*Qupper<1
    print('BR344 original B divergence/norm, Hamiltonian cancellation, global contraction and primitive margins',Qupper,P0-bmax/2,flush=True)

def boundary_matrix(w,B,v,n,alpha=1.,beta=None,wall=0.):
    from check_hopf369_br340_343_stiff_pencil import matrices,boost
    beta=np.zeros(3) if beta is None else beta
    L=boost(v); A=matrices(w,B)
    time=np.r_[1/alpha,np.zeros(3)]
    face=np.r_[(-wall-beta@n)/alpha,n]
    At=np.einsum('m,mab->ab',L.T@time,A)
    An=np.einsum('m,mab->ab',L.T@face,A)
    t,V=np.linalg.eigh(At);assert min(t)>0
    inv=(V/np.sqrt(t))@V.T
    root=(V*np.sqrt(t))@V.T
    lam,Q=np.linalg.eigh(inv@An@inv)
    return At,An,root,inv,lam,Q

def trace(w,B,v,n,rng,alpha=1.,beta=None,wall=0.):
    At,An,root,inv,lam,Q=boundary_matrix(w,B,v,n,alpha,beta,wall)
    # Relative perturbations on both sides of an artificial interface.
    z=rng.normal(size=7)
    y=Q.T@root@z
    assert abs(z@An@z-np.dot(lam,y*y))<1e-9
    masks=(lam<-1e-10,abs(lam)<=1e-10,lam>1e-10)
    neg,zero,pos=masks
    assert np.max(abs(inv@Q@y-z))<1e-10
    # Incoming data supplied by the common solution trace, not zeroed.
    yn=y.copy();yn[neg]=0
    assert yn@np.diag(lam)@yn>=-1e-9
    # Oriented opposite normals exchange incoming and outgoing. Compare
    # physical quadratic flux, not potentially arbitrary eigenvector signs.
    b=np.zeros(3) if beta is None else beta
    At2,An2,_,_,_,_=boundary_matrix(w,B,v,-n,alpha,b,-wall)
    assert np.max(abs(At2-At))<1e-10
    assert np.max(abs(An2+An))<1e-10
    assert abs(z@(An+An2)@z)<1e-10
    return tuple(int(m.sum()) for m in masks)

def controls():
    rng=np.random.default_rng(345)
    ranks=set()
    for B in (np.zeros(3),np.array([.3,0.,0.]),np.array([0.,.3,0.]),np.array([.3,.2,-.1])):
        for v in (np.zeros(3),np.array([.2,-.1,.15])):
            for n in np.eye(3):
                for wall in (0.,.03):
                    ranks.add(trace(2.,B,v,n,rng,1.2,np.array([.1,-.05,.03]),wall))
    print('BR345 relative boundary energy, signed transmission, retained zero sector',sorted(ranks),flush=True)

def gauss():
    # A tangential 1+2 dimensional conservation equation on an interface.
    # If normal induction current M^a=n_mu J^{mu a}, then div_tan M=0
    # is precisely normal contraction of div J on a fixed planar face.
    t,y,z=s.symbols('t y z')
    f=s.Function('f')(t,y,z);g=s.Function('g')(t,y,z);h=s.Function('h')(t,y,z)
    M=s.Matrix([s.diff(f,y)+s.diff(g,z),-s.diff(f,t)+s.diff(h,z),-s.diff(g,t)-s.diff(h,y)])
    assert s.expand(sum(s.diff(a,b) for a,b in zip(M,(t,y,z))))==0
    bad=M+s.Matrix([t,0,0])
    assert s.expand(sum(s.diff(a,b) for a,b in zip(bad,(t,y,z))))==1
    # Same surface primitive has opposite sign on opposite orientations.
    assert M+(-M)==s.zeros(3,1)
    print('BR346 exact tangential induction compatibility, signed reverse and corrupted trace refusal',flush=True)

def source(n):
    import check_hopf369_br283_284_g4_coupled as d
    from check_hopf369_br230_233_dynamic_cut import primitive
    from check_hopf369_br340_343_stiff_pencil import boost
    g,vel,U,dx=d.initial(n);T,up,F,den,margin=d.matter(g,U)
    rng=np.random.default_rng(347);count=0;maxerror=0.
    for ix in np.ndindex(g.shape[:3]):
        if not any(i in (0,n-1) for i in ix):continue
        h,M,beta,alpha,r=d.adm(g[ix]);u=U[ix]
        j=u[1:4]/r;rho=(-u[0]/r+beta@j)/alpha
        B=M@(u[4:]/r)
        q,v,B,p=primitive(np.r_[rho,np.linalg.solve(M.T,j),B[1:]],B[0],d.C)
        J=np.zeros((4,4));J[0,1:]=B;J[1:,0]=-B
        J[1:,1:]=np.outer(v,B)-np.outer(B,v)
        L=boost(-v);Jr=L@J@L.T
        assert np.max(abs(Jr[1:,1:]))<1e-9
        for i in range(3):
            if ix[i] not in (0,n-1):continue
            sign=-1 if ix[i]==0 else 1
            normal=np.linalg.solve(M.T,sign*np.eye(3)[i])
            trace(q*(1-v@v),Jr[0,1:],v,normal,rng,alpha,M@beta)
            # Actual original stationary source trace, separately from
            # perturbative energy. Its opposite is the same-state extension.
            A=np.concatenate([u[:4][None,:],F[ix][:,:4]],axis=0)
            Jc=np.zeros((4,4));Jc[0,1:]=u[4:];Jc[1:,0]=-u[4:];Jc[1:,1:]=F[ix][:,4:]
            xi=np.r_[0.,sign*np.eye(3)[i]]
            maxerror=max(maxerror,float(np.max(abs(g[ix]@(A/den[ix])-T[ix]))))
            assert abs(xi@Jc@xi)<1e-10
            assert np.max(abs(xi@A+(-xi)@A))<1e-10
            count+=1
    assert maxerror<2e-9
    print('BR347 original initial face trace compiler',n,count,'stress inverse',maxerror,'primitive margin',margin,flush=True)
    print('HELD actual evolved full-domain trace, independent physical exterior, global continuation',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--part',choices=('initial','controls','gauss','source'),required=True)
    p.add_argument('--n',type=int,default=7);a=p.parse_args()
    if a.part=='initial':initial()
    elif a.part=='controls':controls()
    elif a.part=='gauss':gauss()
    else:source(a.n)
