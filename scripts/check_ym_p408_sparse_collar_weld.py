"""Actual SU2 sparse common-collar phase weld. Finite source diagnostics only."""
from itertools import product, combinations
import numpy as np
from check_ym_p408_continuous_block_weld import route,path,I0
from check_ym_p408_joint_phase_strip import mul,inv,step,plaq


def run(b,beta,nc):
    T=8; N=nc*(b+2)+1; L=(T,N,b+3,b+3)
    sites=list(product(*(range(n) for n in L[1:])))
    cubes=[]; trees={}
    for c in range(nc):
        off=c*(b+2); interior=set(product(range(off+1,off+b+1),range(1,b+1),range(1,b+1)))
        root=(off,1,1); cubes.append(interior)
        for x in interior:trees[x]=route(root,x,interior|{root})
    owner={x:c for c,B in enumerate(cubes) for x in B}
    ed=[[] for _ in cubes]; mixed=[[] for _ in cubes]; ext=[]
    for x in sites:
        for i in range(1,4):
            y=step((0,*x),i,L)[1:]; ids={owner[z] for z in (x,y) if z in owner}
            assert len(ids)<=1
            if ids:
                c=next(iter(ids));ed[c].append((x,i));mixed[c].append((x,i))
            else:ext.append((x,i))
    gaps=((0,1),(4,5));collars=((2,3),(6,7)); collar_times=set(sum(collars,())); gapof={t:j for j,g in enumerate(gaps) for t in g}
    rng=np.random.default_rng(369+b+nc);a=rng.normal(size=(3,*L,4,3))*.25/np.sqrt(beta);r=np.linalg.norm(a,axis=-1)
    U=np.concatenate([np.cos(r)[...,None],a*np.sinc(r/np.pi)[...,None]],axis=-1)
    for t in collar_times:
        for x,i in ext:U[:,t,*x,i]=U[0,t,*x,i]
        for x in sites:
            if x not in owner:U[:,t,*x,0]=U[0,t,*x,0]
    raw=U.copy(); G={(k,t,x):path(raw,k,t,trees[x],L) if x in trees else I0 for k,t,x in product(range(3),range(T),sites)}
    for k,t,x,i in product(range(3),range(T),sites,range(4)):
        y=step((t,*x),i,L);U[k,t,*x,i]=mul(mul(G[k,t,x],raw[k,t,*x,i]),inv(G[k,y[0],y[1:]]))
    V=U.copy(); n=0
    def reset():U[:]=V
    def apply(t,c,g):
        if t in gapof:U[:,t]=np.roll(V[:,t],-g,axis=0)
        else:
            for x,i in ed[c]:U[:,t,*x,i]=np.roll(V[:,t,*x,i],-g,axis=0)
            for x in cubes[c]:U[:,t,*x,0]=np.roll(V[:,t,*x,0],-g,axis=0)
    def energy(t,c):return beta*sum(plaq(U,k,(t,*x),0,i,L) for x,i in mixed[c] for k in range(3))
    def vmul(a,b):
        x,y=a[...,1:],b[...,1:]
        return np.concatenate([(a[...,0]*b[...,0]-np.sum(x*y,axis=-1))[...,None],a[...,0,None]*y+b[...,0,None]*x+np.cross(x,y)],axis=-1)
    def full():
        z=0.
        for i,j in combinations(range(4),2):
            a=U[...,i,:];b=U[...,j,:]
            p=vmul(a,np.roll(b,-1,axis=i+1));q=vmul(b,np.roll(a,-1,axis=j+1))
            z+=np.sum(1-np.sum(p*q,axis=-1))
        return beta*z
    base=full(); E={};keys=[('g',i) for i in range(2)]+[(t,c) for t in sorted(collar_times) for c in range(nc)]
    label=lambda t,c:('g',gapof[t]) if t in gapof else (t,c)
    edges=[]
    for t in range(T):
        s=(t+1)%T
        if t in gapof and s in gapof:continue
        for c in range(nc):
            arr=np.empty(3)
            for d in range(3):reset();apply(s,c,d);arr[d]=energy(t,c)
            E[t,c]=arr
            for g,h in product(range(3),repeat=2):
                reset();apply(t,c,g);apply(s,c,h)
                assert abs(energy(t,c)-arr[(h-g)%3])<1e-10;n+=1
            edges.append((keys.index(label(t,c)),keys.index(label(s,c)),arr-arr[0]))
    for _ in range(12):
        reset();g=rng.integers(0,3,len(keys))
        for t in range(T):
            for c in range(nc):apply(t,c,g[keys.index(label(t,c))])
        pred=sum(e[(g[j]-g[i])%3] for i,j,e in edges)
        assert abs(full()-base-pred)<1e-8;n+=1
    # Direct enumeration of the COMPLETE phase law, and exact collar integration.
    phases=np.array(list(product(range(3),repeat=len(keys))),dtype=np.int8)
    logp=-sum(e[(phases[:,j]-phases[:,i])%3] for i,j,e in edges);p=np.exp(logp-logp.max());p/=p.sum()
    direct=np.zeros((3,3));np.add.at(direct,(phases[:,0],phases[:,1]),p)
    mat=lambda e:np.exp(-e[(np.arange(3)[None,:]-np.arange(3)[:,None])%3]+e.min())
    diam=lambda A:max(np.ptp(np.log(A[i]/A[j])) for i,j in product(range(3),repeat=2))
    K=np.ones((3,3));delta=0.
    for ts in collars:
        t0=ts[0]-1;t1=ts[-1];prodmat=np.ones((3,3))
        for c in range(nc):
            M=np.eye(3)
            for t in range(t0,t1+1):M=M@mat(E[t,c])
            prodmat*=M/M.max();delta+=diam(M)
            assert np.max(np.abs(M-np.roll(np.roll(M,1,axis=0),1,axis=1)))<1e-10;n+=1
        K*=prodmat if t0==1 else prodmat.T
    K/=K.sum();assert np.max(abs(K-direct))<1e-11;n+=1
    assert np.max(abs(np.log(9*K)))<=delta+1e-12;n+=1
    # A nonseparable test on both full gap histories, plus a worst-sign test.
    v=V[:,0,0,0,0,1,1];w=V[:,4,0,0,0,1,2];H=np.sin(3*v[:,None]+2*w[None,:]+v[:,None]*w[None,:])
    Hworst=np.sign(K-np.roll(K,1,axis=0));tv=np.sum(abs(K-np.roll(K,1,axis=0)))
    bound=min(2.,2*np.expm1(delta))
    for h in (H,Hworst):assert abs(np.sum((K-np.roll(K,1,axis=0))*h))<=bound+1e-12;n+=1
    assert tv<=bound+1e-12;n+=1
    # Pin a score slice in either collar. The isolated gap retains two bridges.
    for ts in collars:
        start=ts[0]-1;end=ts[-1];left=0 if start==1 else 1;right=1-left
        other=collars[1] if start==1 else collars[0]
        for s in ts:
            isolated=left if s-start>=end+1-s else right
            for pins in product(range(3),repeat=nc):
                for h in range(3):
                    keep=(phases[:,1-isolated]==h)
                    for c in range(nc):keep &= phases[:,keys.index((s,c))]==pins[c]
                    prob=np.bincount(phases[keep,isolated],weights=p[keep],minlength=3);prob/=prob.sum()
                    q=np.ones(3);cap=0.
                    for c in range(nc):
                        M=np.eye(3)
                        for t in range(other[0]-1,other[-1]+1):M=M@mat(E[t,c])
                        q*=M[h,:] if isolated==left else M[:,h];cap+=diam(M)
                        M=np.eye(3)
                        for t in (range(start,s) if isolated==left else range(s,end+1)):M=M@mat(E[t,c])
                        q*=M[:,pins[c]] if isolated==left else M[pins[c],:];cap+=diam(M)
                    q/=q.sum();assert np.max(abs(prob-q))<1e-10;n+=1
                    assert np.max(abs(np.log(3*prob)))<=cap+1e-10;n+=1
    print('b',b,'cubes',nc,'beta',beta,'histories',len(phases),'diameter sum',delta,'shift L1',tv,'checks',n,flush=True)
    return n

if __name__=='__main__':
    print('PASS',sum(run(b,v,n) for b,n in ((1,1),(1,2),(2,1)) for v in (2.3,20.,100.)),'actual compact collar phase comparisons')
