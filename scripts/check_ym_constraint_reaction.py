"""Transported-root mean through quadratic order, with connector gauges.
Actual dyadic 16-path family; finite jet and projected-shell controls only.
"""
import itertools as it
import numpy as np
from check_ym_shell_connection_bracket import H, coarse_project
from check_ym_outer_cubic_weld import curvature, primitive, second

OFF=list(it.product(range(2),repeat=4))

def grad(v):return np.stack([np.roll(v,-1,i)-v for i in range(4)])
def sample(a,r):return np.roll(a,tuple(-v for v in r),axis=(0,1,2,3))[::2,::2,::2,::2]
def plus(r,i):return tuple(v+(j==i) for j,v in enumerate(r))
def product(pairs):
    a,b=map(np.zeros_like,pairs[0])
    for x,y in pairs:b=b+y+np.cross(a,x);a=a+x
    return a,b

def connector(a,b,r,offset=(0,0,0,0)):
    pos=offset;f=[]
    for i in range(4):
        if r[i]:f.append((sample(a[i],pos),sample(b[i],pos)));pos=plus(pos,i)
    return f

def additive(a):return np.stack([sum((sample(a[i],r)+sample(a[i],plus(r,i)) for r in OFF))/16 for i in range(4)])
def cmean(a):return sum(product(connector(a,a*0,r))[0] for r in OFF if any(r))/16

def gauge(a,b,h,k):
    # g=exp(t h+t^2 k), U -> g_x U g_(x+i)^-1
    u=[];v=[]
    for i in range(4):
        p,q=product([(h,k),(a[i],b[i]),(-np.roll(h,-1,i),-np.roll(k,-1,i))]);u.append(p);v.append(q)
    return np.stack(u),np.stack(v)

def block(a,b,strip=True):
    # At degree two the implicit mean log is exactly the mean of path logs.
    u=[];v=[]
    for i in range(4):
        q=[];e=plus((0,0,0,0),i);end=plus(e,i)
        for r in OFF:
            f=connector(a,b,r)+[(sample(a[i],r),sample(b[i],r)),(sample(a[i],plus(r,i)),sample(b[i],plus(r,i)))]+[(-x,-y) for x,y in reversed(connector(a,b,r,end))]
            q.append(product(f))
        u.append(sum(x for x,y in q)/16);v.append(sum(y for x,y in q)/16)
    a1,b1=np.stack(u),np.stack(v)
    if strip:return gauge(a1,b1,-cmean(a),-cmean(b))
    return a1,b1

def Q2(a):return block(a,a*0)[1]
def mix(a,b):return (Q2(a+b)-Q2(a-b))/2

def check():
    rng=np.random.default_rng(369);n=0
    def eq(a,b,tol=0):
        nonlocal n
        assert np.max(abs(a-b))<=tol,(np.max(abs(a-b)),tol);n+=1
    # All these fixtures use small integers and dyadic averages, exactly represented.
    for N in (4,8):
        for seed in range(3):
            a=rng.integers(-2,3,(4,N,N,N,N,3)).astype(float);b=rng.integers(-2,3,a.shape).astype(float)
            h=rng.integers(-2,3,a.shape[1:]).astype(float);k=rng.integers(-2,3,h.shape).astype(float)
            x,y=block(a,b,False);u,v=block(a,b);eq(u,additive(a));eq(v,additive(b)+Q2(a))
            ap,bp=gauge(a,b,h,k);xp,yp=block(ap,bp,False)
            xx,yy=gauge(x,y,h[::2,::2,::2,::2],k[::2,::2,::2,::2]);eq(xp,xx);eq(yp,yy)
            # Exact composed jet, versus summing deposited quadratic contributions.
            z,w=a,b;deposit=np.zeros_like(b);linear=a
            for _ in range(int(np.log2(N))):
                z,w=block(z,w);deposit=additive(deposit)+Q2(linear);linear=additive(linear)
                eq(z,linear)
                t=b
                for __ in range(int(np.log2(N//linear.shape[1]))):t=additive(t)
                eq(w,t+deposit)
    # Actual projected curvature columns (not artificial input curvature).
    N=8
    def impulse(root,plane,color):
        f=np.zeros((N,)*4+(6,));f[(*root,plane)]=1
        return f[...,None]*np.eye(3)[color]
    def E(f,L):return np.stack([coarse_project(f[...,c],L) for c in range(3)],axis=-1)
    f=impulse((0,0,0,0),0,0);g=impulse((2,0,0,0),1,1)
    fi=E(f,1)-E(f,2);fj=E(g,2)-E(g,4)
    def corrected(F,m):
        W=primitive(F);T=W
        for _ in range(int(np.log2(m))):T=additive(T)
        eq(curvature(T),np.zeros_like(curvature(T)),1e-10)
        # On the finite torus remove harmonic mean, then solve exact gradient.
        W=W-W.mean(axis=(1,2,3,4),keepdims=True);T=T-T.mean(axis=(1,2,3,4),keepdims=True)
        phi=np.stack([H({(i,):T[i,...,c] for i in range(4)})[()] for c in range(3)],axis=-1)
        eq(grad(phi),T,1e-10)
        lift=phi
        for i in range(4):lift=np.repeat(lift,m,axis=i)
        v=(np.arange(m)+1.)**2*(m-np.arange(m))**2;v/=v.mean()
        bump=np.prod(np.stack(np.meshgrid(*([v]*4),indexing="ij")),axis=0)
        lift*=np.tile(bump,(N//m,)*4)[...,None]
        W=W-grad(lift);eq(curvature(W),F,1e-10)
        T=W
        for _ in range(int(np.log2(m))):T=additive(T)
        eq(T,np.zeros_like(T),1e-10);eq(W.mean(axis=(1,2,3,4)),np.zeros((4,3)),1e-10)
        return W
    W,V=corrected(fi,2),corrected(fj,4)
    # Fine shell vanishes after step one, so only its first quadratic deposit survives.
    direct=(block(*block(W+V,(W+V)*0))[1]-block(*block(W-V,(W-V)*0))[1])/2
    term=additive(mix(W,V));eq(direct,term,1e-10)
    eq(mix(additive(W),additive(V)),np.zeros_like(term),1e-10)
    # Endpoint gauge identity: pure-gauge terminal curve with zero first-order output
    # has second-order output a gradient, even with a nonzero constant first gauge.
    m=2;z=np.zeros((4,m,m,m,m,3));h=np.broadcast_to(np.array([1.,2.,-1.]),z.shape[1:]);k=rng.integers(-2,3,h.shape).astype(float)
    a,b=gauge(z,z,h,k);eq(a,z);eq(b,-grad(k));eq(curvature(b),np.zeros_like(curvature(b)))
    # A transverse terminal pairing sees the actual nonzero mixed constraint deposit.
    reaction=float(np.linalg.norm(curvature(term)))
    assert reaction>1e-10;n+=1
    # Full cubic after matching the constraint: project a2 to enforce its terminal
    # linear output -Q2, in additive gauge. Test the stationary pairing by a
    # Fourier saddle external curvature in the actual E4 range.
    external=E(impulse((0,0,0,0),2,2),4)
    q=primitive(external);coarse=additive(additive(q));lift=term
    for i in range(1,5):lift=np.repeat(lift,4,axis=i)
    a2=-lift
    for i in range(4):
        mask=(np.arange(N)%4==3).reshape(tuple(N if j==i else 1 for j in range(4))+(1,))
        a2[i]*=mask
    eq(additive(additive(a2)),-term,1e-10)
    # fine curl contraction equals that of its stationary projection
    f2=curvature(a2);projected=E(f2,4)
    eq(np.sum(external*f2),np.sum(external*projected),1e-10)
    # The actual rooted mean at two levels must be pure gauge to quadratic
    # order when the connector-stripped output has been constrained to zero.
    for w in (W,V,W+V,W-V):
        dep=block(*block(w,w*0))[1];lift=dep
        for i in range(1,5):lift=np.repeat(lift,4,axis=i)
        for i in range(4):lift[i]*=(np.arange(N)%4==3).reshape(tuple(N if j==i else 1 for j in range(4))+(1,))
        x,y=block(*block(w,-lift));eq(x,np.zeros_like(x),1e-10);eq(y,np.zeros_like(y),1e-10)
        x,y=block(*block(w,-lift,False),False)
        eq(curvature(x),np.zeros_like(curvature(x)),1e-10)
        eq(curvature(y)+second(x,x)/2,np.zeros_like(curvature(y)),1e-10)
    # Exact scale sum of the deposits and full rooted Gram count.
    from fractions import Fraction as F
    for J in range(1,13):
        L=2**J
        for j in range(1,J+1):
            sj=2**(j-1)
            for i in range(1,j+1):
                si=2**(i-1);dep=sum(F(2**(l-1)*si**3,sj*L**3) for l in range(1,i+1))
                assert dep<=F(2*si**4,sj*L**3);n+=1
                assert dep**2*F(L,si)**4<=4*F(si,sj)**4*F(sj,L)**2;n+=1
    # A distinct zero-constraint acceleration makes no change to this reaction.
    eq(np.sum(external*fi),0,1e-10)
    print('actual projected mixed constraint curl norm',reaction,'stationary pairing',np.sum(external*f2))
    print('PASS',n,'dyadic path/endpoint gauge, shell correction and mixed deposit controls')
if __name__=='__main__':check()
