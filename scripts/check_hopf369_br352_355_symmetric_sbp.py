"""BR352–355: frozen original-source symmetric principal SBP energy.
This is a linear principal-block test, not a nonlinear or full linearized
Einstein-RMHD solver. SAT constraint defects are explicitly retained.
"""
import argparse
import numpy as np
from scipy.sparse.linalg import LinearOperator,gmres
from check_hopf369_br312_conformal_adm_sbp import sbp,derivative
from check_hopf369_br340_343_stiff_pencil import matrices,boost

def mv(A,z):
    return np.einsum('...ij,...j->...i',A,z)

def setup(n,mode):
    dx=3/(n-1);D,h=sbp(n,dx)
    x=np.linspace(-1.5,1.5,n)
    X=np.stack(np.meshgrid(x,x,x,indexing='ij'),axis=-1)
    A=np.empty((4,n,n,n,7,7))
    if mode=='original':
        import check_hopf369_br283_284_g4_coupled as d
        from check_hopf369_br230_233_dynamic_cut import primitive
        g,_,U,dx0=d.initial(n);assert abs(dx-dx0)<1e-14
    for ix in np.ndindex((n,n,n)):
        if mode=='original':
            _,M,beta,alpha,r=d.adm(g[ix]);u=U[ix]
            j=u[1:4]/r;rho=(-u[0]/r+beta@j)/alpha
            B=M@(u[4:]/r)
            q,v,B,p=primitive(np.r_[rho,np.linalg.solve(M.T,j),B[1:]],B[0],d.C)
            w=q*(1-v@v)
            J=np.zeros((4,4));J[0,1:]=B;J[1:,0]=-B
            J[1:,1:]=np.outer(v,B)-np.outer(B,v)
            L=boost(-v);Jr=L@J@L.T
            assert np.max(abs(Jr[1:,1:]))<1e-9
            B=Jr[0,1:]
        else:
            w=2.;B=np.array([.3,.2,-.1]);v=np.zeros(3)
            M=np.eye(3);beta=np.zeros(3);alpha=1.
        L=boost(v);R=matrices(w,B)
        cov=[np.r_[1/alpha,np.zeros(3)]]
        cov.extend(np.r_[-beta[i]/alpha,np.linalg.solve(M.T,np.eye(3)[i])] for i in range(3))
        for k,c in enumerate(cov):
            A[(k,)+ix]=np.einsum('m,mab->ab',L.T@c,R)
    assert np.min(np.linalg.eigvalsh(A[0]))>0
    assert np.max(abs(A-A.swapaxes(-1,-2)))<1e-12
    W=np.einsum('i,j,k->ijk',h,h,h)
    return D,h,W,A,X

def operator(D,h,A,sat=True,split=True):
    inv=np.linalg.inv(A[0])
    grad=sum(derivative(A[i+1],D,i) for i in range(3))
    faces=[]
    for i in range(3):
        fw=np.multiply.outer(h,h)
        for side,sgn in ((0,-1),(-1,1)):
            sl=[slice(None)]*3;sl[i]=side;sl=tuple(sl)
            N=sgn*A[i+1][sl]
            vals,V=np.linalg.eigh(A[0][sl])
            root=(V*np.sqrt(vals)[...,None,:])@V.swapaxes(-1,-2)
            ir=(V/np.sqrt(vals)[...,None,:])@V.swapaxes(-1,-2)
            lam,Q=np.linalg.eigh(ir@N@ir)
            minus=root@((Q*np.minimum(lam,0.)[...,None,:])@Q.swapaxes(-1,-2))@root
            plus=N-minus
            faces.append((sl,side,fw,N,minus,plus))
    def apply(z):
        out=np.zeros_like(z)
        for i in range(3):
            az=mv(A[i+1],z)
            if split:
                out-=.5*(derivative(az,D,i)+mv(A[i+1],derivative(z,D,i)))
            else:out-=mv(A[i+1],derivative(z,D,i))
        # Split form plus coefficient derivative restores nonconservative
        # principal consistency in the continuum, retaining volume work.
        if split:out+=.5*mv(grad,z)
        if sat:
            for sl,side,fw,N,minus,plus in faces:
                out[sl]+=mv(minus,z[sl])/h[side]
        return mv(inv,out)
    return apply,faces,grad

def pair(W,x,y):
    return float(np.sum(W[...,None]*x*y))

def energy(W,A,z):
    return pair(W,z,mv(A[0],z))/2

def ledger(W,A,faces,grad,z,sat=True):
    volume=pair(W,z,mv(grad,z))/2
    boundary=0.
    for sl,side,fw,N,minus,plus in faces:
        zz=z[sl]
        Q=plus-minus if sat else N
        boundary+=float(np.sum(fw*np.sum(zz*mv(Q,zz),axis=-1)))/2
    return volume,boundary

def gauss(D,z):
    return sum(derivative(z[...,4+i],D,i) for i in range(3))

def run(n,mode,steps):
    D,h,W,A,X=setup(n,mode)
    op,faces,grad=operator(D,h,A)
    raw,_,_=operator(D,h,A,sat=False)
    rng=np.random.default_rng(352)
    z=rng.normal(size=X.shape[:3]+(7,))*.01
    v,b=ledger(W,A,faces,grad,z)
    assert b>=-1e-12
    assert abs(pair(W,z,mv(A[0],op(z)))-v+b)<2e-10
    vr,br=ledger(W,A,faces,grad,z,False)
    assert abs(pair(W,z,mv(A[0],raw(z)))-vr+br)<2e-10
    # Pointwise coefficient-work bound in the A0 metric.
    ev,Q=np.linalg.eigh(A[0]);ir=(Q/np.sqrt(ev)[...,None,:])@Q.swapaxes(-1,-2)
    K=float(np.max(abs(np.linalg.eigvalsh(ir@grad@ir))))
    assert abs(v)<=K*energy(W,A,z)+1e-10
    if mode=='constant':
        # Raw rest-frame induction is a discrete curl and div curl=0.
        assert np.max(abs(gauss(D,raw(z))))<1e-10
        # SAT generally alters Gauss. Retain its exact signed injection.
        debt=gauss(D,op(z)-raw(z))
        assert np.max(abs(gauss(D,op(z))-debt))<1e-10
        print('BR353 constant Gauss SAT injection',float(np.max(abs(debt))),flush=True)
    else:
        # Rest-frame magnetic perturbation is NOT coordinate densitized B.
        # Do not treat its plain divergence as physical Gauss.
        print('BR353 original variable chart: physical Gauss transport not yet discretized',flush=True)
    dt=.002
    assert dt*K/2<1
    shape=z.shape;N=z.size
    mat=LinearOperator((N,N),matvec=lambda x:x-dt/2*op(x.reshape(shape)).ravel())
    for k in range(steps):
        old=z.copy()
        rhs=(old+dt/2*op(old)).ravel()
        sol,info=gmres(mat,rhs,rtol=1e-11,atol=1e-13,maxiter=100)
        assert info==0
        z=sol.reshape(shape);mid=(old+z)/2
        defect=(z-old)/dt-op(mid)
        volume,boundary=ledger(W,A,faces,grad,mid)
        residual=pair(W,mid,mv(A[0],defect))
        delta=energy(W,A,z)-energy(W,A,old)
        assert abs(delta-dt*(volume-boundary+residual))<2e-10
        growth=(1+dt*K/2)/(1-dt*K/2)
        assert energy(W,A,z)<=growth*energy(W,A,old)+dt*abs(residual)/(1-dt*K/2)+1e-10
        print('BR354',mode,n,k+1,'energy',energy(W,A,z),'coefficient work',volume,
              'outflow+damping',boundary,'linear solve power defect',residual,'growth bound',growth,flush=True)
    print('HELD full variable-chart lower order terms, physical Gauss SAT, nonlinear coupled discretization',flush=True)

def convergence():
    # Exact smooth periodic constant-coefficient pressure/light mode
    # with B=0, w=1; no SAT boundary or original physical source claim.
    errors=[]
    for n in (16,32,64):
        dx=2*np.pi/n;x=np.arange(n)*dx
        D=lambda z:(np.roll(z,-1,axis=0)-np.roll(z,1,axis=0))/(2*dx)
        z=np.zeros((n,7));z[:,0]=z[:,1]=np.sin(x)
        A=matrices(1.,np.zeros(3))
        op=lambda y:-mv(A[1],D(y))
        dt=.2*dx;steps=int(np.ceil(.5/dt));dt=.5/steps
        mat=LinearOperator((z.size,z.size),matvec=lambda y:y-dt/2*op(y.reshape(z.shape)).ravel())
        for _ in range(steps):
            sol,info=gmres(mat,(z+dt/2*op(z)).ravel(),rtol=1e-12,atol=1e-14)
            assert info==0
            z=sol.reshape(z.shape)
        err=float(np.sqrt(dx*np.sum((z[:,0]-np.sin(x-.5))**2)))
        errors.append(err)
    assert errors[0]>errors[1]>errors[2]>0
    rates=np.log2(np.array(errors[:-1])/errors[1:])
    assert min(rates)>1.8
    print('BR355 periodic light-mode three-level errors',errors,'orders',rates.tolist(),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--part',choices=('constant','original','convergence'),required=True)
    p.add_argument('--n',type=int,default=5);p.add_argument('--steps',type=int,default=3)
    a=p.parse_args()
    if a.part=='convergence':convergence()
    else:run(a.n,a.part,a.steps)
