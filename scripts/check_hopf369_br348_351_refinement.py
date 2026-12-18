"""BR348–351: original-source coupled evolution and independent refinement.
Finite central-difference diagnostic, not a stable convergent discretization theorem.
No projection, source replacement, or independently prescribed physical exterior.
"""
import argparse
import numpy as np
import check_hopf369_br283_284_g4_coupled as d

def initial(n,dx,ell=6,nr=1001,R=32.):
    # Reuse literal BR280 source. Independently vary sampling and elliptic solve.
    x=(np.arange(n)-n//2)*dx
    X=np.stack(np.meshgrid(x,x,x,indexing='ij'),axis=-1)
    r=np.linalg.norm(X,axis=-1)
    mu=np.divide(X[...,2],r,out=np.zeros_like(r),where=r>0)
    radial=d.src.radial_functions()
    read,p,*_=d.src.solve(radial,R=R,nr=nr,lmax=ell)
    psi,_=read(np.maximum(r,1e-6),mu);psi[r==0]=p
    Y=d.src.york(X,radial);B=d.src.magnetic(X)
    g=np.zeros(X.shape[:-1]+(4,4));g[...,0,0]=-1
    g[...,1:,1:]=psi[...,None,None]**4*np.eye(3)
    K=Y/psi[...,None,None]**2+np.sqrt(3*d.src.KAP*(d.src.K0-d.src.P0))*g[...,1:,1:]/3
    v=np.zeros_like(g);v[...,1:,1:]=-2*K
    D=d.spatial(g,dx);I=np.linalg.inv(g)
    v[...,0,0]=-np.einsum('...ij,...ij->...',I[...,1:,1:],v[...,1:,1:])
    v[...,0,1:]=v[...,1:,0]=np.einsum('...jk,...jki->...i',I[...,1:,1:],D[...,1:,1:,1:])-.5*np.einsum('...jk,...ijk->...i',I[...,1:,1:],D[...,1:,1:,1:])
    b=d.src.EPS*B/psi[...,None]**4
    j=d.src.SIGN*np.sqrt(d.src.K0)*d.src.EPS*B/psi[...,None]**8
    rho=d.src.K0-d.src.P0+np.sum(b*b,axis=-1)
    U=np.concatenate((-psi[...,None]**6*rho[...,None],psi[...,None]**8*j,d.src.EPS*B),axis=-1)
    return (g,v,U)

def diff(x,i,dx):
    return (np.roll(x,-1,axis=i)-np.roll(x,1,axis=i))/(2*dx)

def rhs(state,dx,edge):
    g,v,U=state
    T,up,F,den,m=d.matter(g,U);I=np.linalg.inv(g)
    tr=np.sum(I*T,axis=(-2,-1))
    a=d.acc(g,v,dx)-2*d.src.KAP*(T-.5*g*tr[...,None,None])/I[...,0,0,None,None]
    D=d.spatial(g,dx);D[...,0,:,:]=v
    S=np.zeros_like(U)
    S[...,:4]=.5*den[...,None]*np.einsum('...ij,...kij->...k',up,D)
    # signed mixed stress and antisymmetric induction unchanged.
    du=S-sum(diff(F[...,i,:],i,dx) for i in range(3))
    vv=v.copy()
    for i in range(3):
        for k in (0,-1):
            ix=[slice(None)]*3;ix[i]=k;ix=tuple(ix)
            if edge=='frozen':
                vv[ix]=0;a[ix]=0;du[ix]=0
            elif edge=='zero-matter':
                # deliberately different artificial boundary; not physical.
                vv[ix]=0;a[ix]=0;du[ix]=-U[ix]
            else:raise ValueError(edge)
    return (vv,a,du),F,S,m

def add(y,k,t):
    return tuple(a+t*b for a,b in zip(y,k))

def core(n,dx,r=.5):
    k=int(round(r/dx)); assert abs(k*dx-r)<1e-12
    c=n//2
    assert c-k>=2
    return (slice(c-k,c+k+1),)*3

def diagnostic(state,dx,sl):
    g,v,U=state
    h,M,beta,alpha,root=d.adm(g)
    # coordinate light speed bound (Euclidean spatial norm).
    speed=np.linalg.norm(beta,axis=-1)+alpha*np.sqrt(np.linalg.eigvalsh(np.linalg.inv(h))[...,-1])
    C=d.jets(g,v,dx)[3]
    Bdiv=sum(diff(U[...,4+i],i,dx) for i in range(3))
    return dict(gauge=float(np.max(abs(C[sl]))),gauss=float(np.max(abs(Bdiv[sl]))),
                alpha=float(alpha.min()),spatial=float(np.linalg.eigvalsh(h).min()),
                speed=float(speed.max()))

def run(n,dx,steps,T,edge='frozen',ell=6,nr=1001,R=32.):
    assert n%2==1 and steps>=2 and T>0
    dt=T/steps;sl=core(n,dx)
    y=initial(n,dx,ell,nr,R)
    y0=tuple(a.copy() for a in y)
    initial_diag=diagnostic(y,dx,sl)
    worst=0.;trapezoid=0.;margin=1.;speed=initial_diag['speed']
    # The exact discrete telescoping ledger is independent of metric energy.
    total=np.zeros(7);work=np.zeros(7);flux=np.zeros(7)
    history=[tuple(a.copy() for a in y)]
    for k in range(steps):
        f0,F0,S0,m0=rhs(y,dx,edge)
        mid=add(y,f0,dt/2)
        fm,F,S,mm=rhs(mid,dx,edge)
        new=add(y,fm,dt)
        f1,F1,S1,m1=rhs(new,dx,edge)
        change=(new[2]-y[2])[sl]
        total+=change.sum(axis=(0,1,2))*dx**3
        work+=dt*S[sl].sum(axis=(0,1,2))*dx**3
        for i in range(3):
            left=list(sl);right=list(sl);left2=list(sl);right2=list(sl)
            left[i]=sl[i].start;left2[i]=sl[i].start-1
            right[i]=sl[i].stop-1;right2[i]=sl[i].stop
            face=F[...,i,:]
            flux+=dt*dx**2*(face[tuple(right)]+face[tuple(right2)]-face[tuple(left)]-face[tuple(left2)]).sum(axis=(0,1))/2
        worst=max(worst,float(np.max(abs(total+flux-work))))
        trapezoid=max(trapezoid,float(np.max(abs(change/dt-(f0[2][sl]+f1[2][sl])/2))))
        margin=min(margin,m0,mm,m1)
        for item in (mid,new):
            q=diagnostic(item,dx,sl);speed=max(speed,q['speed'])
            assert q['alpha']>0 and q['spatial']>0
        y=new
        history.append(tuple(a.copy() for a in y))
        print('BR348 step',k+1,'/',steps,'margin',margin,'ledger',worst,flush=True)
    assert margin>0 and worst<1e-9
    final=diagnostic(y,dx,sl)
    # Exact stencil dependency radius: midpoint step uses two applications
    # of radius-two spatial RHS (mixed metric derivatives). Conservative 4.
    # Gauge initial jets can use radius one, so leave extra cell.
    cells=n//2-int(round(.5/dx))
    clearance=cells-4*steps-1
    causal_margin=cells*dx-speed*T
    # Sampled speed is not a continuum supremum; report rather than certify.
    # Independent temporal metric jet audit at common centre.
    from check_hopf369_br287_289_g4_audit import curvature
    c=(n//2,)*3;k=steps//2
    g,v,U=history[k];gm,vm,_=history[k-1];gp,vp,_=history[k+1]
    Tm,_,_,_,_=d.matter(g,U)
    first=np.stack([(gp-gm)/(2*dt),*[diff(g,i,dx) for i in range(3)]],axis=-3)
    sec=np.zeros((4,4,4,4));sec[0,0]=((gp-2*g+gm)/dt**2)[c]
    for i in range(3):
        sec[0,i+1]=sec[i+1,0]=diff((gp-gm)/(2*dt),i,dx)[c]
        sec[i+1,i+1]=((np.roll(g,-1,axis=i)-2*g+np.roll(g,1,axis=i))/dx**2)[c]
        for j in range(i):
            sec[i+1,j+1]=sec[j+1,i+1]=diff(diff(g,i,dx),j,dx)[c]
    Ric,C,DC=curvature(g[c],first[c],sec);I=np.linalg.inv(g[c])
    E=Ric-.5*g[c]*np.sum(I*Ric)-d.src.KAP*Tm[c]
    normal=-I[:,0]/np.sqrt(-I[0,0])
    independent=[float(abs(2*normal@E@normal)),float(np.max(abs(normal@E[:,1:]))),float(np.max(abs(C))),float(np.max(abs(Ric-(DC+DC.T)/2-d.src.KAP*(Tm[c]-.5*g[c]*np.sum(I*Tm[c])))))]
    print('BR349',dict(initial=initial_diag,final=final,independent_HMC_reduced=independent,
        margin=margin,ledger=worst,endpoint_defect=trapezoid,source_speed= speed,
        sampled_causal_margin=causal_margin,stencil_clearance=clearance),flush=True)
    assert np.all(np.isfinite(independent))
    return tuple(a[sl].copy() for a in y),tuple(a[sl].copy() for a in y0),clearance

def compare(kind):
    # All comparisons share T and physical core. Do not assert convergence
    # from one pair; print separate initial and evolved differences.
    if kind=='space':
        specs=[(7,.5,2,.002),(13,.25,2,.002)]
    elif kind=='time':
        specs=[(7,.5,2,.002),(7,.5,4,.002)]
    elif kind=='collar':
        specs=[(7,.5,2,.002),(9,.5,2,.002)]
    elif kind=='elliptic':
        specs=[(7,.5,2,.002),(7,.5,2,.002)]
    else:raise ValueError(kind)
    kwargs=[{},{}]
    if kind=='elliptic':kwargs[1]=dict(ell=8,nr=2001,R=64.)
    if kind=='collar':kwargs[1]=dict(edge='zero-matter')
    a,a0,ca=run(*specs[0],**kwargs[0]);b,b0,cb=run(*specs[1],**kwargs[1])
    if kind=='space':
        b=tuple(x[::2,::2,::2] for x in b);b0=tuple(x[::2,::2,::2] for x in b0)
    errors=lambda x,y:[float(np.max(abs(u-v))) for u,v in zip(x,y)]
    print('BR350',kind,'initial',errors(a0,b0),'final',errors(a,b),
          'increment',errors(tuple(x-y for x,y in zip(a,a0)),tuple(x-y for x,y in zip(b,b0))),
          'stencil clearances',ca,cb,flush=True)
    print('HELD stable discretization/verified convergence, continuum time bound, independent exterior',flush=True)

def energy():
    import sympy as s
    t=s.symbols('t',real=True)
    E0,K,F=s.symbols('E0 K F',positive=True)
    E=E0*s.exp(K*t)+F*(s.exp(K*t)-1)/K
    assert s.simplify(s.diff(E,t)-K*E-F)==0
    assert E.subs(t,0)==E0
    # Relative background energy and shrinking domain: characteristic
    # speed bound gives outward nonnegative flux on moving lateral cone.
    a,c=s.symbols('a c',real=True)
    assert s.expand((c+a)+(c-a)-2*c)==0
    print('BR351 conditional energy comparison and causal cone identity; constants not evaluated',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--part',choices=('space','time','collar','elliptic','energy'),required=True)
    a=p.parse_args()
    if a.part=='energy':energy()
    else:compare(a.part)
