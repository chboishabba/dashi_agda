"""Literal transported SU2 mean through cubic order; exact bordered Hessian checks.
Finite algebra/geometry only, not an interacting pressure or physical gap test.
"""
import itertools as it
import numpy as np
import sympy as sp

OFF=list(it.product(range(2),repeat=4))

def mul(p,q):
    a,b,c=p; x,y,z=q
    return (a+x,b+y+np.cross(a,x),c+z+np.cross(a,y)+np.cross(b,x)
            +(np.cross(a,np.cross(a,x))+np.cross(x,np.cross(x,a)))/3)

def prod(p):
    a=np.zeros_like(p[0][0]); out=(a,a,a)
    for q in p:out=mul(out,q)
    return out

def neg(p):return tuple(-a for a in p)
def sample(a,r):return np.roll(a,tuple(-v for v in r),axis=(0,1,2,3))[::2,::2,::2,::2]
def plus(r,i):return tuple(v+(j==i) for j,v in enumerate(r))
def stack(p):return tuple(np.stack([a[i] for a in p]) for i in range(3))
def average(p):return tuple(sum(a[i] for a in p)/len(p) for i in range(3))

def edge(p,i,r):return tuple(sample(a[i],r) for a in p)
def connector(p,r,offset=(0,0,0,0)):
    pos=offset; f=[]
    for i in range(4):
        if r[i]:f.append(edge(p,i,pos));pos=plus(pos,i)
    return f

def additive(a):return np.stack([sum(sample(a[i],r)+sample(a[i],plus(r,i)) for r in OFF)/16 for i in range(4)])

def cmean(p):
    z=tuple(np.zeros_like(a[0,::2,::2,::2,::2]) for a in p)
    paths=[connector(p,r) for r in OFF]
    return tuple(sum(sum((a[i] for a in h),z[i]) for h in paths)/16 for i in range(3))

def block(p,strip=True,verify=False):
    out=[]
    for i in range(4):
        paths=[];end=plus(plus((0,0,0,0),i),i)
        for r in OFF:
            paths.append(prod(connector(p,r)+[edge(p,i,r),edge(p,i,plus(r,i))]+[neg(a) for a in reversed(connector(p,r,end))]))
        a,b,c=average(paths)
        # mean log(exp(h_y) exp(-m))=0, not the explicit log average.
        correction=sum(np.cross(h,np.cross(h,a)) for h,_,_ in paths)/48
        m=(a,b,c-correction)
        if verify:
            residual=average([mul(h,neg(m)) for h in paths])
            assert max(np.max(abs(x)) for x in residual)<2e-10
        out.append(m)
    if not strip:return stack(out)
    g=neg(cmean(p))
    return stack([prod([g,out[i],tuple(-np.roll(a,-1,i) for a in g)]) for i in range(4)])

def zero(a):return (a,np.zeros_like(a),np.zeros_like(a))
def lift(a):
    n=2*a.shape[1];v=a.copy()
    for i in range(1,5):v=np.repeat(v,2,axis=i)
    for i in range(4):v[i]*=(np.arange(n)%2==1).reshape(tuple(n if i==j else 1 for j in range(4))+(1,))
    return v

def cubic(a,depth):
    p=zero(a)
    for _ in range(depth):p=block(p)
    return p[2]

def test_paths():
    rng=np.random.default_rng(408);checks=0;late=[]
    def eq(a,b,tol=3e-9):
        nonlocal checks
        assert np.max(abs(a-b))<tol,np.max(abs(a-b));checks+=1
    for n in (4,8):
        for _ in range(2):
            u=np.zeros((4,n,n,n,n,3));w=u.copy()
            u[...,0]=rng.integers(-2,3,u.shape[:-1]);w[...,1]=rng.integers(-2,3,w.shape[:-1]);w-=lift(additive(w))
            eq(additive(w),np.zeros_like(additive(w)))
            p=block(zero(u+w),verify=True);eq(p[0],additive(u+w))
            for x in (u,w):
                a,b,c=block(zero(x),verify=True);eq(a,additive(x));eq(b,np.zeros_like(b));eq(c,np.zeros_like(c))
            # Homogeneous cubic polarization: two equal shell directions.
            def uww(d):return cubic(u+w,d)+cubic(u-w,d)-2*cubic(u,d)
            def uuw(d):return cubic(u+w,d)-cubic(u-w,d)-2*cubic(w,d)
            early=uww(1);other=uuw(1)
            for d in range(2,int(np.log2(n))):
                early=additive(early);other=additive(other)
                eq(uww(d),early)
                late.append(float(np.max(abs(uuw(d)-other))))
    assert max(late)>1e-6;checks+=1
    print('literal mean cubic/path checks',checks,'late one-shell-leg source max',max(late))
    return checks

def test_border():
    rng=np.random.default_rng(369);checks=0
    def mat():return sp.Matrix(rng.integers(-3,4,(2,2)).tolist())
    I=sp.eye(2);O=sp.zeros(2);t=sp.Symbol('t')
    for _ in range(24):
        K=mat();K=K.T*K
        A=mat();A=A+A.T;B=mat();Z=mat();Z=Z+Z.T
        A2=mat();A2=A2+A2.T;B2=mat();Z2=mat();Z2=Z2+Z2.T
        C,E,F,D=mat(),mat(),mat(),mat()
        B0=sp.BlockMatrix([[I,O,O],[O,K,I],[O,I,O]]).as_explicit()
        B1=sp.BlockMatrix([[A,B,C.T],[B.T,Z,E.T],[C,E,O]]).as_explicit()
        B2=sp.BlockMatrix([[A2,B2,F.T],[B2.T,Z2,D.T],[F,D,O]]).as_explicit()
        G=B0.inv();direct=sp.trace(G*B2-G*B1*G*B1)/2
        short=sp.trace(A2-A*A)/2-2*sp.trace(B*C)+sp.trace(C.T*K*C)+sp.trace(D-E*E)
        assert direct==short;checks+=1
        # Exact determinant comparison at a rational nonzero chart parameter.
        M=B0+B1/100+B2/20000
        Jz=M[4:6,:2];Jy=M[4:6,2:4];L=M[:4,:4]
        if Jy.det()!=0:
            W=I.col_join(-Jy.inv()*Jz)
            assert M.det()==Jy.det()**2*(W.T*L*W).det();checks+=1
        # Invariance of the stationary coefficient under a nonorthogonal fine change.
        P=sp.eye(4);P[0,2]=2;P[1,3]=-3
        R=sp.diag(P,I);N=R.T*M*R
        assert N.det()==M.det()*P.det()**2;checks+=1
    print('exact bordered determinant/trace checks',checks)
    return checks

if __name__=='__main__':
    n=test_border()+test_paths();print('PASS',n,'finite controls')
