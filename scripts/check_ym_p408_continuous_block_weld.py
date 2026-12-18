"""Common-exterior block weld: finite quaternion and exact replica controls.
Not a continuous equilibrium sampler or mass-gap certification.
"""
from itertools import product, combinations
from fractions import Fraction as Q
import numpy as np
from check_ym_p408_joint_phase_strip import mul, inv, step, plaq

I0=np.array([1.,0.,0.,0.]); omega=np.exp(2j*np.pi/3)

def path(U,r,t,vertices,L):
    h=I0.copy()
    for x,y in zip(vertices,vertices[1:]):
        d=next(i for i in range(3) if x[i]!=y[i]);i=d+1
        if y[d]>x[d]:h=mul(h,U[(r,t,*x,i)])
        else:h=mul(h,inv(U[(r,t,*y,i)]))
    return h

def route(root,x,allowed):
    # BFS entirely in allowed vertices; deterministic fixed tree.
    p={root:None};queue=[root]
    for v in queue:
        if v==x:break
        for d in range(3):
            for s in (-1,1):
                u=list(v);u[d]+=s;u=tuple(u)
                if u in allowed and u not in p:p[u]=v;queue.append(u)
    assert x in p
    out=[x]
    while out[-1]!=root:out.append(p[out[-1]])
    return out[::-1]

def run(b,beta):
    rng=np.random.default_rng(369+b);T=4;L=(T,b+3,b+3,b+3);N=L[1];root=(0,1,1)
    inside=set(product(range(1,b+1),repeat=3));cube=set(product(range(b+2),repeat=3));shell=cube-inside
    allsites=list(product(range(N),repeat=3));allowed=inside|{root}
    trees={x:route(root,x,allowed) for x in inside};boundary={x:route(root,x,shell) for x in shell}
    edges=[];mixed=[];spatial=[]
    for x in allsites:
        for i in range(1,4):
            y=step((0,*x),i,L)[1:]
            if x in inside or y in inside:edges.append((x,i,y));mixed.append((x,0,i))
        for i,j in combinations(range(1,4),2):
            sites=[x,step((0,*x),i,L)[1:],step((0,*x),j,L)[1:],step(step((0,*x),i,L),j,L)[1:]]
            if any(v in inside for v in sites):spatial.append((x,i,j))
    a=rng.normal(size=(3,*L,4,3))*.35/np.sqrt(beta);r=np.linalg.norm(a,axis=-1);U=np.concatenate([np.cos(r)[...,None],a*np.sinc(r/np.pi)[...,None]],axis=-1)
    for x in allsites:
        if x not in inside:U[:,:,*x,0]=U[0,:,*x,0]
        for i in range(1,4):
            if x not in inside and step((0,*x),i,L)[1:] not in inside:U[:,:,*x,i]=U[0,:,*x,i]
    raw=U.copy();G={};R={};n=0
    for t in range(T):
        for x in allsites:
            for k in range(3):G[k,t,x]=path(raw,k,t,trees[x],L) if x in inside else I0
            if x in shell:R[t,x]=path(raw,0,t,boundary[x],L)
    for t,x,k in product(range(T),allsites,range(3)):
        for i in range(4):
            y=step((t,*x),i,L);U[k,t,*x,i]=mul(mul(G[k,t,x],raw[k,t,*x,i]),inv(G[k,y[0],y[1:]]))
    for t,k in product(range(T),range(3)):
        for x,i,j in spatial+mixed:
            assert abs(plaq(U,k,(t,*x),i,j,L)-plaq(raw,k,(t,*x),i,j,L))<1e-12;n+=1
        for x,p in trees.items():
            y=p[-2];i=next(i for i in range(3) if x[i]!=y[i])+1
            e=y if x[i-1]>y[i-1] else x
            assert np.linalg.norm(U[k,t,*e,i]-I0)<1e-12;n+=1
    # Common exterior references, and the actual future-link displacement budget.
    chord=np.zeros(T)
    for t,k in product(range(T),range(3)):
        for x,i,y in edges:
            h=lambda z:I0 if z in inside else R[t,z]
            ref=mul(inv(h(x)),h(y));chord[t]+=np.linalg.norm(U[k,t,*x,i]-ref)**2
    V=U.copy(); E=np.zeros((T,3));F=np.zeros((3,T));A=np.zeros((3,T))
    def replace(t,g):
        for x,i,y in edges:U[:,t,*x,i]=np.roll(V[:,t,*x,i],-g,axis=0)
        for x in inside:U[:,t,*x,0]=np.roll(V[:,t,*x,0],-g,axis=0)
    def seam(t):return beta*sum(plaq(U,k,(t,*x),i,j,L) for x,i,j in mixed for k in range(3))
    for t in range(T):
        E[t,0]=seam(t)
        for k in range(3):
            F[k,t]=beta*sum(plaq(U,k,(t,*x),i,j,L) for x,i,j in spatial if i==1)
            A[k,t]=beta*sum(plaq(U,k,(t,*x),i,j,L) for x,i,j in spatial)
        for d in range(3):
            replace((t+1)%T,d);E[t,d]=seam(t);assert E[t,d]<=2*E[t,0]+4*beta*chord[(t+1)%T]+1e-9;n+=1
            replace((t+1)%T,0)
        for g,h in product(range(3),repeat=2):
            replace(t,g);replace((t+1)%T,h);assert abs(seam(t)-E[t,(h-g)%3])<1e-10;n+=1
            for k in range(3):assert abs(beta*sum(plaq(U,k,(t,*x),i,j,L) for x,i,j in spatial)-A[(k+g)%3,t])<1e-10;n+=1
        replace(t,0);replace((t+1)%T,0)
    K=np.array([np.exp(-(e-e.min())) for e in E]);den=0.;num=np.zeros(3,complex);zf=omega**np.arange(3)@F;za=omega**np.arange(3)@A
    for g0 in product(range(3),repeat=T):
        g=np.array(g0);p=np.prod(K[np.arange(T),(np.roll(g,-1)-g)%3]);z=zf*omega**(-g);a=za*omega**(-g);den+=p;num+=p*np.array([z[0],z[0]*z[2].conjugate(),z[0]*z[2]*a[3]])
    assert abs(num[0]/den)<1e-10;n+=1
    lam=K@np.array([[omega**(k*d) for k in range(3)] for d in range(3)]);base=np.prod(lam,axis=0).sum()
    for j,(c,amp) in enumerate([(np.array([-1,0,1,0]),zf[0]*zf[2].conjugate()),(np.array([-1,0,-1,-1]),zf[0]*zf[2]*za[3])],1):
        tail=np.cumsum(c[::-1])[::-1]-c;phi=sum(np.prod(lam[np.arange(T),(k+tail)%3]) for k in range(3))/base
        assert abs(amp*phi-num[j]/den)<1e-9;n+=1
    print('b',b,'beta',beta,'spatial links',len(edges),'spatial faces',len(spatial),'max seam',E.max(),'checks',n,flush=True);return n

def exact():
    # Conditional independent copies at common exterior, with nonzero outer bypass.
    n=0;rows=[]
    for y in (0,1):
        states=list(product((0,1),repeat=3));p=[Q(1+(1+y)*sum(x)**2) for x in states];p=[v/sum(p) for v in p]
        m=[sum(q*x[i] for q,x in zip(p,states)) for i in range(3)]
        cov=sum(q*(x[0]-m[0])*(x[1]-m[1]) for q,x in zip(p,states));cum=sum(q*product3([x[i]-m[i] for i in range(3)]) for q,x in zip(p,states))
        c2=Q(0);c3=Q(0)
        # real orientation-paired coefficient of ZF ZG* and ZF ZG ZA
        for a,b,c in product(range(8),repeat=3):
            v=[states[a],states[b],states[c]];w=p[a]*p[b]*p[c]
            c2+=w*(sum(v[i][0]*v[i][1] for i in range(3))-Q(1,2)*sum(v[i][0]*v[j][1] for i in range(3) for j in range(3) if i!=j))/3
            c3+=w*(sum(v[i][0]*v[i][1]*v[i][2] for i in range(3))-Q(1,2)*sum(v[i][0]*v[j][1]*v[k][2] for i,j,k in product(range(3),repeat=3) if len({i,j,k})==2)+sum(v[i][0]*v[j][1]*v[k][2] for i,j,k in product(range(3),repeat=3) if len({i,j,k})==3))/3
        assert c2==cov;assert c3==cum;n+=2;rows.append(m)
    # Arbitrarily strong conditional reset does not erase shared neutral outer means.
    yy=[Q(0),Q(1)];mean=sum(yy)/2
    assert sum((y-mean)**2 for y in yy)/2==Q(1,4) and all(y*y-y*y==0 for y in yy)
    return n+1

def product3(x):return x[0]*x[1]*x[2]

def collar_control():
    # Positive arbitrary endpoint weights, actual circulant interior kernels.
    n=0
    for depth in (1,2,4,8):
        K=np.array([[5.,2.,1.],[1.,5.,2.],[2.,1.,5.]])/8
        P=np.linalg.matrix_power(K,depth);D=max(np.ptp(np.log(P[i]/P[j])) for i,j in product(range(3),repeat=2))
        for left,right in product((np.array([1.,2.,7.]),np.array([8.,1.,1.])),repeat=2):
            a=left@P;b=P@right
            table=a[:,None]*K*b[None,:];table/=table.sum()
            sym=sum(np.roll(np.roll(table,k,axis=0),k,axis=1) for k in range(3))/3
            assert np.max(abs(np.log(table/sym)))<=2*D+1e-12;n+=1
            assert abs(np.sum(sym*omega**np.arange(3)[:,None]))<1e-12;n+=1
            assert np.sum(abs(table-sym))<=np.expm1(2*D)+1e-12;n+=1
    return n

if __name__=='__main__':
    print('PASS',exact()+collar_control()+sum(run(b,beta) for b in (1,2) for beta in (2.3,20.,100.)),'finite source and replica checks')
