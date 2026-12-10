"""Exact zero-support reopening of the existing normalized plasma split.
Synthetic donor-limited diffusion; no photoionization or discharge calibration.
"""
import heapq
import numpy as np
from scipy.sparse import csc_matrix
from atmospheric_plasma_core import ReactiveColumn
from atmospheric_heterogeneous_core import LocalMaxwell

class IncrementalGreen:
    def __init__(self,C,dt,tol=1e-13):
        C=csc_matrix(C,dtype=float);h=dt/2
        q=h*h*max(np.asarray(abs(C).sum(axis=0)).ravel())*max(np.asarray(abs(C).sum(axis=1)).ravel())
        if not 0<q<1 or not 0<tol<1:raise ValueError('outside polynomial regime')
        self.H=-h*h*(C.T@C);self.degree=0
        while q**(self.degree+1)/(1-q)>tol:self.degree+=1
        self.bound=q**(self.degree+1)/(1-q);self.columns={};self.products=0
    def acquire(self,s):
        s=np.asarray(s,int);new=[int(i) for i in s if i not in self.columns]
        if new:
            n=self.H.shape[0];T=csc_matrix((np.ones(len(new)),(new,np.arange(len(new)))),shape=(n,len(new)));K=T.copy()
            for _ in range(self.degree):
                self.products+=int(np.dot(np.diff(self.H.indptr),np.bincount(T.indices,minlength=n)));T=self.H@T;K=K+T
            for j,i in enumerate(new):self.columns[i]=K[:,j].tocsc()
        return np.column_stack([self.columns[int(i)][s,0].toarray().ravel() for i in s]) if len(s) else np.empty((0,0))

def affordable_extent(cap,budget,cost,iterations=52):
    """Convex cost on [0,cap], cost(0)=0; return feasible lower endpoint."""
    if cap<0 or budget<0:raise ValueError('negative cap/budget')
    if cost(cap)<=budget:return cap
    lo,hi=0.,cap
    for _ in range(iterations):
        mid=(lo+hi)/2
        if mid==lo or mid==hi:break
        if cost(mid)<=budget:lo=mid
        else:hi=mid
    return lo

class AdaptiveReactive(ReactiveColumn):
    def __init__(self,nx,nz,G,C,seeds,dt,adaptive=True,diffusion=.15):
        self.cache=IncrementalGreen(C,dt);s=np.flatnonzero(np.any(G[:,seeds]!=0,axis=1))
        super().__init__(nx,nz,G,C,seeds,dt,green=self.cache.acquire(s))
        self.nx,self.nz=nx,nz;self.adaptive=adaptive;self.diffusion=diffusion
        if not np.isfinite(diffusion) or diffusion<0:raise ValueError('invalid diffusion')
        self.active=np.arange(self.ne);self.nodes=np.arange(self.nv)
        self.active_incident={int(i):np.union1d(self.incident[a],self.incident[b]) for i,(a,b) in enumerate(self.ends)}
        self.scans=0;self.edge_visits=0;self.node_visits=0;self.rebuilds=0;self.max_block=0;self.last_support=None
    def occupied(self):
        self.scans+=self.nv;return np.flatnonzero(np.any(self.pop[:,1:]!=0,axis=1))
    def transport_edges(self):
        if not self.adaptive:
            for i in self.active:self.edge_visits+=1;yield int(i)
            return
        # Same increasing-edge split; earlier edges are never revisited this stage.
        occupied=self.occupied()
        if len(occupied)==self.nv:
            for i in self.active:self.edge_visits+=1;yield int(i)
            return
        heap=list({int(i) for v in occupied for i in self.incident[v]});heapq.heapify(heap);queued=set(heap)
        while heap:
            i=heapq.heappop(heap);self.edge_visits+=1;yield i
            for v in self.ends[i]:
                if np.any(self.pop[v,1:]!=0):
                    for j in self.incident[v]:
                        j=int(j)
                        if j>i and j not in queued:queued.add(j);heapq.heappush(heap,j)
    def reaction_nodes(self):
        for v in (self.occupied() if self.adaptive else self.nodes):self.node_visits+=1;yield int(v)
    def diffuse(self):
        records=[];old=self.total()
        for i in self.transport_edges():
            a,b=self.ends[i]
            for sp,z in ((1,1),(2,-1),(3,-1)):
                proposal=self.dt*self.diffusion*(self.pop[a,sp]-self.pop[b,sp]);sign=1 if proposal>=0 else -1
                donor,recv=(a,b) if sign==1 else (b,a);amount=min(abs(proposal),self.pop[donor,sp]);d=self.D[i]
                p0,p1=self.pop[donor,sp],self.pop[recv,sp];edges=self.active_incident[i] if sp!=2 else np.array([i]);oldm=self.m[edges].copy();oldD=self.D[edges].copy()
                def trial(x):
                    impulse=z*sign*x;self.pop[donor,sp]=p0-x;self.pop[recv,sp]=p1+x;self.D[i]=d-impulse
                    newm=self.local_mass(edges);dd=self.D[edges]-oldD;dm=newm-oldm
                    delta=float(np.sum((2*oldD*dd+dd*dd-oldD*oldD*dm/oldm)/newm)/2)
                    return impulse,newm,delta
                amount=affordable_extent(amount,self.heat[donor],lambda x:trial(x)[2]);impulse,newm,delta=trial(amount)
                self.m[edges]=newm;self.heat[donor]-=delta
                records.append([int(i),sp,int(donor),int(recv),float(proposal),float(sign*amount),float(proposal-sign*amount),float(impulse),int(np.sign(impulse)),bool(impulse==0),delta])
        return records,self.total()-old
    def step(self,I,t,react=True,drift=True):
        old=self.total();diff,err=self.diffuse();s=np.flatnonzero(self.m!=1)
        if self.last_support is None or not np.array_equal(s,self.last_support):
            self.solver=LocalMaxwell(self.nx,self.nz,self.dt,self.m,s,green=self.cache.acquire(s));self.last_support=s.copy();self.rebuilds+=1
        self.max_block=max(self.max_block,len(s));r=super().step(I,t,react,drift);rec=self.trace[-1];rec['diffusion']=diff;rec['diffusion_energy_error']=err;rec['green_support']=s.tolist()
        rec['zero_schedule']={'edge_count':self.ne,'node_count':self.nv,'diffusion_visited':sorted({x[0] for x in diff}),'drift_visited':sorted({x[0] for x in rec['transfers']}),'reaction_visited':sorted({x[0] for x in rec['reactions']})}
        r['combined_work']=self.total()-old-rec['source_work'];return r
