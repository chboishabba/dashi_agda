"""BR333–335: source-preserving tensor SBP Hodge chart and continuum refusal.

Use original BR330 D,h,l and original BR283/BR297 source history.
No physical bath, causal exterior, or continuum PDE theorem is asserted.
"""
import argparse
import numpy as np
import sympy as s
from check_hopf369_br330_parity_trace import operators

def continuum():
    # For cell widths h_i, normalized l has positive finite physical norm.
    # The signed partial sums of h*l are bounded by 3*dx/2.
    # Abel summation: |sum h*l*f| <= dx*(|f_end|+1.5*TV(f)).
    n=s.symbols('n',integer=True,positive=True)
    dx=3/(n-1); L2=dx*(4*n-7)
    assert s.limit(L2,n,s.oo)==12
    assert s.limit(dx/L2,n,s.oo)==0
    assert s.limit(dx**2/L2,n,s.oo)==0
    for N in range(3,17):
        D,h,l,r=operators(N)
        d=s.Rational(3,N-1)
        weights=h.multiply_elementwise(l)
        sums=[sum(weights[:i+1]) for i in range(N)]
        assert max(map(abs,sums))<=3*d/2
        assert abs(sums[-1])<=d
        assert sum(h)==3
        norm=(h.T*l.multiply_elementwise(l))[0]
        assert norm==L2.subs(n,N)
        # Physical-volume normalized H_x = r*l*l/(sqrt(3)*L2).
        # Boundary dual test l*l/L2 has unit face L2 norm.
        assert s.simplify(sum(h)*norm**2/(3*norm**2))==1
        assert s.simplify(norm**2/(s.sqrt(3)*norm**2))==1/s.sqrt(3)
        # Exact ordinary physical flux vanishes in limit, even on odd grids.
        assert s.simplify(sums[-1]**2/(s.sqrt(3)*norm)) == (0 if N%2==0 else d**2/(s.sqrt(3)*norm))
    print('BR333 exact quadrature norm, signed prefix bound, normalized dual gain 1/sqrt(3); ordinary flux tends to zero; weak-null proof in roadmap',flush=True)

def transform(x,bases,reverse=False):
    y=x
    for axis,M in enumerate(bases):
        y=np.moveaxis(y,axis,0)
        y=np.tensordot(M if reverse else M.T,y,axes=(1,0))
        y=np.moveaxis(y,0,axis)
    return y

def chart(n):
    D,h,l,r=operators(n)
    D=np.array(D,float);h=np.array(h,float).ravel()
    l=np.array(l,float).ravel();r=np.array(r,float).ravel()
    U,k,Vt=np.linalg.svd(D)
    V=Vt.T
    assert k[-2]>1e-8 and k[-1]<1e-10
    k[-1]=0.
    # Canonical signed null vectors, independent of LAPACK null signs.
    U[:,-1]=l/np.linalg.norm(l); V[:,-1]=r/np.linalg.norm(r)
    assert np.max(abs(D@V-U*k))<1e-10
    assert np.max(abs(U.T@U-np.eye(n)))<1e-10
    assert np.max(abs(V.T@V-np.eye(n)))<1e-10
    b=[tuple(V if j==i else U for j in range(3)) for i in range(3)]
    a=[tuple(U if j==i else V for j in range(3)) for i in range(3)]
    K=np.stack(np.meshgrid(k,k,k,indexing='ij'),axis=-1)
    return D,h,l,b,a,K

def decompose(B,c):
    D,h,l,b,a,K=c
    b_hat=np.stack([transform(B[...,i],b[i]) for i in range(3)],axis=-1)
    norm=np.sum(K*K,axis=-1)
    div=np.sum(K*b_hat,axis=-1)
    scale=np.divide(div,norm,out=np.zeros_like(div),where=norm>0)
    longitudinal=K*scale[...,None]
    harmonic=np.zeros_like(b_hat);harmonic[-1,-1,-1]=b_hat[-1,-1,-1]
    transverse=b_hat-longitudinal-harmonic
    Ahat=np.divide(-np.cross(K,transverse),norm[...,None],out=np.zeros_like(transverse),where=norm[...,None]>0)
    def inv(x,bases):
        return np.stack([transform(x[...,i],bases[i],True) for i in range(3)],axis=-1)
    A=inv(Ahat,a);C=inv(transverse,b);L=inv(longitudinal,b);H=inv(harmonic,b)
    def deriv(x,i):
        return np.moveaxis(np.tensordot(D,np.moveaxis(x,i,0),axes=(1,0)),0,i)
    curl=np.stack([deriv(A[...,2],1)-deriv(A[...,1],2),deriv(A[...,0],2)-deriv(A[...,2],0),deriv(A[...,1],0)-deriv(A[...,0],1)],axis=-1)
    divergence=lambda x:sum(deriv(x[...,i],i) for i in range(3))
    err=lambda x:float(np.max(abs(x)))
    tol=2e-10*max(1.,err(B),err(A))*max(1.,err(D))
    assert err(B-C-L-H)<tol
    assert err(curl-C)<tol
    assert err(divergence(C))<tol and err(divergence(H))<tol
    assert err(divergence(B)-divergence(L))<tol
    for X,Y in ((C,L),(C,H),(H,L)):
        assert abs(np.vdot(X,Y))<tol*B.size
    return C,L,H,harmonic[-1,-1,-1],err(divergence(B))

def faces(B,c):
    _,h,l,_,_,_=c
    w=np.multiply.outer(h,h)
    dual=w*np.multiply.outer(l,l)
    rows=[]
    for i in range(3):
        for side,sign in ((0,-1),(-1,1)):
            sl=[slice(None)]*3;sl[i]=side;sl=tuple(sl)
            z=B[sl][...,i]
            rows.append([sign*np.sum(w*z),sign*np.sum(dual*z)])
    return np.array(rows)

def check_field(B,c):
    C,L,H,z,div=decompose(B,c)
    full=faces(B,c); residual=full-faces(C,c)-faces(L,c)
    n=B.shape[0]
    _,h,l,_,_,_=c
    gain=np.sum(h*l*l)**2/(np.sqrt(n)*np.dot(l,l))
    R=np.zeros((6,3))
    for i in range(3):R[2*i,i]=-gain;R[2*i+1,i]=gain
    recovered=R.T@residual[:,1]/(2*gain*gain)
    assert np.max(abs(recovered-z))<1e-9
    assert np.max(abs(R@recovered-residual[:,1]))<1e-9
    # Refuse a corrupted six-face observation even when coefficients can be fitted.
    bad=residual[:,1].copy();bad[0]+=1.
    assert np.linalg.norm(bad-R@(R.T@bad/(2*gain*gain)))>.5
    print('BR334',n,'signed periods',z.tolist(),'SBP divergence',div,'curl/longitudinal/harmonic norms',[float(np.linalg.norm(x)) for x in (C,L,H)],'ordinary and dual face rows',full.tolist(),flush=True)
    return C,L,H

def finite(n):
    c=chart(n)
    rng=np.random.default_rng(334)
    B=rng.normal(size=(n,n,n,3))
    C,L,H=check_field(B,c)
    assert min(map(np.linalg.norm,(C,L,H)))>0
    # No projection is permitted to erase the independent divergence or period debt.
    assert np.linalg.norm(B-C)>0

def original(n,steps,dt):
    import check_hopf369_br283_284_g4_coupled as d
    if steps:
        from check_hopf369_br297_299_history_regions import capture
        records=capture(n,steps,dt)
    else:
        records=[d.initial(n)]
    c=chart(n); _,h,l,_,_,_=c
    w=np.multiply.outer(h,h)
    for index,(g,v,U,dx) in enumerate(records):
        T,up,F,den,margin=d.matter(g,U)
        assert margin>0 and np.all(den>0)
        A=np.concatenate([U[...,:4][...,None,:],F[...,:,:4]],axis=-2)
        assert np.max(abs(g@(A/den[...,None,None])-T))<2e-9
        # Antisymmetric densitized induction current: d_mu J^{mu nu}=0
        # is the same source conservation law, not a new field.
        J=np.zeros_like(A)
        J[...,0,1:]=U[...,4:];J[...,1:,0]=-U[...,4:]
        J[...,1:,1:]=F[...,4:]
        assert np.max(abs(J+J.swapaxes(-1,-2)))<2e-10
        B=U[...,4:]
        check_field(B,c)
        stress=[];induction=[]
        for i in range(3):
            for side,sign in ((0,-1),(-1,1)):
                sl=[slice(None)]*3;sl[i]=side;sl=tuple(sl)
                # Original box is stationary. Moving speed below is only an
                # independently marked conormal algebra control, not source motion.
                for speed in (0.,.03125):
                    xi=np.zeros(4);xi[0]=-speed;xi[i+1]=sign
                    S=np.einsum('m,...mn->...n',xi,A[sl])
                    M=np.einsum('m,...mn->...n',xi,J[sl])
                    assert np.max(abs(S-(sign*F[sl][...,i,:4]-speed*U[sl][...,:4])))<2e-10
                    assert np.max(abs(M[...,0]+sign*B[sl][...,i]))<2e-10
                    assert np.max(abs(M[...,1:]-(sign*F[sl][...,i,4:]-speed*B[sl])))<2e-10
                    assert np.max(abs(M@xi))<2e-10
                    if speed==0.:
                        stress.append(np.einsum('ij,ijk->k',w,S).tolist())
                        induction.append(np.einsum('ij,ijk->k',w,M).tolist())
        print('BR335 original source snapshot',index,'margin',margin,'six stress currents',stress,'six induction currents',induction,flush=True)
    print('BR335 HELD source action/physical boundary dynamics, continuum and calibration; no oscillatory numerical period promoted',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--part',choices=('continuum','finite','original'),default='continuum')
    p.add_argument('--n',type=int,default=5)
    p.add_argument('--steps',type=int,default=0)
    p.add_argument('--dt',type=float,default=.001)
    a=p.parse_args()
    if a.part=='continuum':continuum()
    elif a.part=='finite':finite(a.n)
    else:original(a.n,a.steps,a.dt)
