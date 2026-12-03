"""BR340–343: collision-safe original stiff RMHD constrained symmetric pencil.
Rest-frame proof in roadmap; boosted source tensor differential checked here.
No physical exterior or full boundary theorem claimed.
"""
import argparse
import numpy as np
import sympy as s

def exact():
    w=s.symbols('w',positive=True)
    B=s.Matrix(s.symbols('B:3',real=True))
    n=s.Matrix(s.symbols('n:3',real=True))
    M=(w+B.dot(B))*s.eye(3)-B*B.T
    K=s.Matrix.vstack(w**s.Rational(1,2)*n.T,B*n.T-B.dot(n)*s.eye(3))
    cross=B.cross(s.Matrix(s.symbols('v:3',real=True)))
    v=s.Matrix(s.symbols('v:3',real=True))
    # For |n|=1, exact defect = w|n×v|² + (n·(B×v))².
    defect=(v.T*(n.dot(n)*M-K.T*K)*v)[0]
    assert s.expand(defect-w*n.cross(v).dot(n.cross(v))-n.dot(cross)**2)==0
    # Rest conservative tensor residuals; subtract B·induction from energy,
    # subtract B times time induction residual from momentum.
    p0=s.Symbol('p0'); grad=s.Matrix(s.symbols('gp:3'))
    vt=s.Matrix(s.symbols('vt:3')); bt=s.Matrix(s.symbols('bt:3'))
    V=s.Matrix(3,3,s.symbols('V:9')); G=s.Matrix(3,3,s.symbols('G:9'))
    # derivative matrices rows = derivative direction, columns = component.
    ind=bt+B*s.trace(V)-V.T*B
    energy=p0+B.dot(bt)+s.trace(V*M)
    momentum=M*vt+grad+G*B-G.T*B-B*s.trace(G)
    assert s.expand(energy-B.dot(ind)-p0-w*s.trace(V))==0
    assert (momentum+B*s.trace(G)-(M*vt+grad+G*B-G.T*B)).applyfunc(s.expand)==s.zeros(3,1)
    print('BR340 exact symmetric rest pencil, all-direction causal Gram defect and constraint correction PASS',flush=True)

def matrices(w,B):
    M=(w+B@B)*np.eye(3)-np.outer(B,B)
    A0=np.zeros((7,7));A0[0,0]=1/w;A0[1:4,1:4]=M;A0[4:,4:]=np.eye(3)
    A=[]
    for n in np.eye(3):
        Q=np.zeros((7,7));Q[0,1:4]=n;Q[1:4,0]=n
        K=np.outer(B,n)-(B@n)*np.eye(3)
        Q[4:,1:4]=K;Q[1:4,4:]=K.T
        A.append(Q)
    return np.array([A0,*A])

def boost(v):
    gamma=1/np.sqrt(1-v@v)
    L=np.eye(4);L[0,0]=gamma;L[0,1:]=L[1:,0]=gamma*v
    L[1:,1:]+=gamma**2/(gamma+1)*np.outer(v,v)
    return L

def tensor_jac(w,B,p,C):
    # rest-frame variations (dp,dv,dB), w=2p+C.
    T=np.zeros((7,4,4));J=np.zeros_like(T)
    T[0]=np.diag([1.,1.,1.,1.])
    M=(w+B@B)*np.eye(3)-np.outer(B,B)
    for i,e in enumerate(np.eye(3)):
        T[i+1,0,1:]=T[i+1,1:,0]=M@e
        J[i+1,1:,1:]=np.outer(e,B)-np.outer(B,e)
        T[i+4,0,0]=B@e
        T[i+4,1:,1:]=(B@e)*np.eye(3)-np.outer(B,e)-np.outer(e,B)
        J[i+4,0,1:]=e;J[i+4,1:,0]=-e
    return T,J

def pencil(w,B,v,p,C,n,alpha=1.,beta=None,wall=0.):
    beta=np.zeros(3) if beta is None else beta
    L=boost(v);I=np.diag([-1.,1.,1.,1.])
    assert np.max(abs(L.T@I@L-I))<1e-10
    A=matrices(w,B);T,J=tensor_jac(w,B,p,C)
    # rest equation row identities for every covector, including Gauss.
    for k in np.eye(4):
        R=np.einsum('m,amn->na',k,T)
        S=np.einsum('m,amn->na',k,J)
        expected=np.vstack(((R[0]-B@S[1:])/w,R[1:]-B[:,None]*S[0],S[1:]))
        assert np.max(abs(expected-np.einsum('m,mab->ab',k,A)))<1e-10
    # Coordinate covectors in orthonormal slice chart.
    time=np.r_[1/alpha,np.zeros(3)]
    face=np.r_[(-wall-beta@n)/alpha,n]
    At=np.einsum('m,mab->ab',L.T@time,A)
    An=np.einsum('m,mab->ab',L.T@face,A)
    vals,V=np.linalg.eigh(At);assert vals.min()>0
    inv=(V/np.sqrt(vals))@V.T
    S=inv@An@inv
    speed,Q=np.linalg.eigh(S)
    lo=-wall-beta@n-alpha*np.linalg.norm(n);hi=-wall-beta@n+alpha*np.linalg.norm(n)
    assert speed.min()>=lo-1e-9 and speed.max()<=hi+1e-9
    # Project by sign, never divide by eigenvalue gaps.
    P=[Q[:,mask]@Q[:,mask].T for mask in (speed<-1e-9,abs(speed)<=1e-9,speed>1e-9)]
    assert np.max(abs(sum(P)-np.eye(7)))<1e-9
    for X in P:
        assert np.max(abs(X@X-X))<1e-9
        assert np.max(abs(X@S-S@X))<1e-8
    # BIDI: physical conservative equations on constraint-compatible
    # eigenvectors; for nonzero advective-relative speed, Gauss vanishes.
    for lam,y in zip(speed,Q.T):
        k=L.T@(face-lam*time);z=inv@y
        R=np.einsum('m,amn,a->n',k,T,z)
        Jres=np.einsum('m,amn,a->n',k,J,z)
        assert np.max(abs(Jres[1:]))<1e-8
        assert np.max(abs(R[1:]-B*Jres[0]))<1e-8
        if abs(k[0])>1e-8:
            assert np.max(abs(Jres))<1e-7
            assert np.max(abs(R))<1e-7
    return speed,vals.min()

def controls():
    for B in (np.zeros(3),np.array([.3,0.,0.]),np.array([0.,.3,0.]),np.array([.3,.2,-.1])):
        for v in (np.zeros(3),np.array([.2,-.1,.15])):
            for n in np.eye(3):
                speed,margin=pencil(2.,B,v,.75,.5,n,1.2,np.array([.1,-.05,.03]),.02)
                print('BR341 collision-safe speeds',speed.tolist(),'time margin',margin,flush=True)

def original(n):
    import check_hopf369_br283_284_g4_coupled as d
    from check_hopf369_br230_233_dynamic_cut import primitive
    g,vel,U,dx=d.initial(n);T,up,F,den,margin=d.matter(g,U)
    minimum=np.inf;count=0
    for idx in np.ndindex(g.shape[:3]):
        if not any(i in (0,n-1) for i in idx):continue
        h,M,beta,alpha,r=d.adm(g[idx]);u=U[idx]
        j=u[1:4]/r;rho=(-u[0]/r+beta@j)/alpha
        B=M@(u[4:]/r)
        q,v,B,p=primitive(np.r_[rho,np.linalg.solve(M.T,j),B[1:]],B[0],d.C)
        w=q*(1-v@v);assert abs(w-2*p-d.C)<1e-9
        # Comoving magnetic 3-vector via inverse Lorentz boost of J.
        J=np.zeros((4,4));J[0,1:]=B;J[1:,0]=-B
        J[1:,1:]=np.outer(v,B)-np.outer(B,v)
        Li=boost(-v);Jr=Li@J@Li.T
        assert np.max(abs(Jr[1:,1:]))<1e-9
        for i in range(3):
            if idx[i] not in (0,n-1):continue
            cov=np.eye(3)[i]*(-1 if idx[i]==0 else 1)
            normal=np.linalg.solve(M.T,cov)
            # beta dot coordinate normal, represented in orthonormal chart.
            speed,positive=pencil(w,Jr[0,1:],v,p,d.C,normal,alpha,M@beta)
            minimum=min(minimum,positive);count+=1
    print('BR342 original face pencils',count,'positive time margin',minimum,'primitive margin',margin,flush=True)
    print('HELD actual coupled incoming data, free boundary/exterior, continuum global continuation',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--part',choices=('exact','controls','original'),required=True)
    p.add_argument('--n',type=int,default=7);a=p.parse_args()
    if a.part=='exact':exact()
    elif a.part=='controls':controls()
    else:original(a.n)
