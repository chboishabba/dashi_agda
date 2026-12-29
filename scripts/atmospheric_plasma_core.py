"""Normalized finite reactive plasma carrier; no physical discharge calibration.
Uses original LocalMaxwell step, sparse polynomial support acquisition, and
conservative donor-limited drift. No claim of nonlinear coarse error control.
"""
import numpy as np
from scipy.sparse import csc_matrix
from atmospheric_heterogeneous_core import LocalMaxwell

def green_block(C, support, dt, tol=1e-13):
    """Neumann polynomial; ||A0^-1 - polynomial|| <= q^(k+1)/(1-q).
    C is the original rectangular curl, ||C||² <= 8. Count sparse nnz work proxy.
    """
    C=csc_matrix(C,dtype=float); ne=C.shape[1]; s=np.asarray(support,int)
    if not np.all(np.isfinite(C.data)) or len(np.unique(s))!=len(s) or np.any(s<0) or np.any(s>=ne): raise ValueError('invalid curl/support')
    h=dt/2; q=float(h*h*max(np.asarray(abs(C).sum(axis=0)).ravel())*max(np.asarray(abs(C).sum(axis=1)).ravel()))
    if not dt>0 or not 0<q<1 or not 0<tol<1: raise ValueError('outside polynomial regime')
    P=csc_matrix((np.ones(len(s)),(s,np.arange(len(s)))),shape=(ne,len(s)))
    H=-h*h*(C.T@C); T=P; K=P[s,:].toarray(); k=0; work=0
    while q**(k+1)/(1-q)>tol:
        work+=int(np.dot(np.diff(H.indptr),np.bincount(T.indices,minlength=ne)))
        T=H@T; K+=T[s,:].toarray(); k+=1
    return K,dict(degree=k,bound=q**(k+1)/(1-q),sparse_products=work,block_entries=len(s)**2)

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

class ReactiveColumn:
    # normalized carriers: neutral, positive, electron, negative; heavy nuclei and charge
    def __init__(self,nx,nz,G,C,nodes,dt,green=None):
        self.G,self.C,self.dt=G,C,dt; self.nodes=np.asarray(nodes,int)
        if len(self.nodes)==0 or len(np.unique(self.nodes))!=len(self.nodes) or np.any(self.nodes<0) or np.any(self.nodes>=G.shape[1]): raise ValueError("invalid material nodes")
        self.support=np.flatnonzero(np.any(G[:,self.nodes]!=0,axis=1)); self.ne,self.nv=G.shape
        self.ends=np.column_stack((np.argmax(G==-1,axis=1),np.argmax(G==1,axis=1)))
        self.incident=[np.flatnonzero(G[:,v]) for v in range(self.nv)]
        inside=np.zeros(self.nv,bool);inside[self.nodes]=True
        self.active=np.flatnonzero(np.all(inside[self.ends],axis=1))
        self.active_incident={int(i):np.union1d(self.incident[self.ends[i,0]],self.incident[self.ends[i,1]]) for i in self.active}
        self.pop=np.zeros((self.nv,4)); self.pop[:,0]=1.; self.pop[self.nodes,0]=.99;self.pop[self.nodes,1:3]=.01
        self.heat=np.ones(self.nv)*.5; self.D=np.zeros(self.ne);self.B=np.zeros(len(C));self.external=np.zeros(self.nv)
        self.m=self.mass(); self.trace=[]
        self.solver=LocalMaxwell(nx,nz,dt,self.m,self.support,green=green)
    def local_mass(self,edges):
        p=self.pop[self.ends[edges]]
        return 1+.25*(p[:,:,1]+p[:,:,3]).sum(axis=1)/2
    def mass(self): return self.local_mass(np.arange(self.ne))
    def chem(self): return .8*self.pop[:,1]-.15*self.pop[:,3]
    def field(self): return (np.sum(self.D*self.D/self.m)+self.B@self.B)/2
    def total(self): return self.field()+self.heat.sum()+self.chem().sum()
    def charge(self): return self.pop[:,1]-self.pop[:,2]-self.pop[:,3]
    def transport_edges(self): return iter(self.active)
    def reaction_nodes(self): return iter(self.nodes)
    def after_drift(self): pass
    def transport_energy(self,sp,donor,recv,amount,old_donor,work,stage): pass
    def reaction_rates(self,v,field):
        n,p,e,a=self.pop[v]
        return [.03*n*e*field**2/(1+field**2),.08*n*e,.12*p*e,.06*p*a]
    def reaction_budget(self,v,k): return self.heat[v]
    def reaction_energy(self,v,k,extent,oldpop,cost): self.heat[v]-=cost
    def step(self,I,t,react=True,drift=True):
        old=self.total(); self.solver.mass=self.m.copy(); E=self.D/self.m
        en,bn,r=self.solver.midpoint(E,self.B,I,np.zeros(self.ne)); Dn=self.m*en
        # Actual Maxwell algebra residual, including approximate Green acquisition.
        defect=Dn-self.D-self.dt*self.C.T@((self.B+bn)/2)+I
        self.D,self.B=Dn,bn;self.external+=self.G.T@I
        source_work=-r['mid']@I
        drift_heat=0.; transfers=[]; reactions=[]; revision=0.; chemical=0.
        for i in self.transport_edges():
            a,b=self.ends[i]
            for sp,z,mu in ((1,1,.04),(2,-1,.35),(3,-1,.02)):
                d=self.D[i]; s=1 if z*d>=0 else -1; donor,recv=(a,b) if s==1 else (b,a)
                proposal=self.dt*mu*abs(d/self.m[i])*self.pop[donor,sp] if drift else 0.
                amount=min(proposal,self.pop[donor,sp],abs(d)); old_donor,old_recv=self.pop[donor,sp],self.pop[recv,sp]
                # Local heavy-ion displacement also changes the incident edge Hodge.
                edges=self.active_incident[int(i)] if sp!=2 else np.array([i])
                oldm=self.m[edges].copy()
                def trial(x):
                    impulse=z*s*x; self.pop[donor,sp]=old_donor-x;self.pop[recv,sp]=old_recv+x;self.D[i]=d-impulse
                    heat=impulse*(2*d-impulse)/(2*self.m[i]);newm=self.local_mass(edges)
                    rev=float(np.sum(self.D[edges]**2*(oldm-newm)/(newm*oldm))/2)
                    return impulse,heat,newm,rev
                amount=affordable_extent(amount,self.heat[donor],lambda x: (lambda r:r[3]-r[1])(trial(x)));impulse,heat,newm,rev=trial(amount)
                self.m[edges]=newm;self.heat[donor]+=heat-rev;drift_heat+=heat;revision+=rev
                self.transport_energy(sp,donor,recv,amount,old_donor,heat-rev,"drift")
                transfers.append([int(i),int(sp),int(donor),int(recv),float(proposal),float(amount),float(proposal-amount),float(impulse),int(np.sign(impulse)),bool(impulse==0),float(heat),float(rev)])
        self.after_drift()
        # Local conservative reactions: ionization, attachment, electron recombination,
        # ion-ion recombination. Rates are synthetic, not atmospheric coefficients.
        stoich=np.array([[-1,1,1,0],[-1,0,-1,1],[1,-1,-1,0],[2,-1,0,-1]],float)
        for v in self.reaction_nodes():
            edges=self.incident[v]; field=float(np.mean(abs(self.D[edges]/self.m[edges])))
            for k,delta in enumerate(stoich):
                rates=self.reaction_rates(v,field)
                proposed=self.dt*rates[k] if react else 0.; neg=delta<0; limited=min(proposed,float(np.min(self.pop[v,neg]/(-delta[neg])))); extent=limited
                oldpop=self.pop[v].copy(); oldchem=self.chem()[v]; oldm=self.m[edges].copy()
                # At fixed D the only changed field energy is on incident edges.
                def trial(x):
                    self.pop[v]=oldpop+x*delta;newm=self.local_mass(edges)
                    rev=float(np.sum(self.D[edges]**2*(oldm-newm)/(newm*oldm))/2);ch=float(x*(.8*delta[1]-.15*delta[3]))
                    return newm,rev,ch
                extent=affordable_extent(extent,self.reaction_budget(v,k),lambda x:sum(trial(x)[1:]));newm,rev,ch=trial(extent)
                self.m[edges]=newm;self.reaction_energy(v,k,extent,oldpop,rev+ch);revision+=rev;chemical+=ch
                reactions.append([int(v),k,float(proposed),float(extent),float(proposed-extent),bool(extent==0),float(rev),float(ch)])
        gauss=float(np.max(abs(-self.G.T@self.D-self.external-self.charge())))
        work=float(self.total()-old-source_work)
        self.trace.append(dict(tick=t,transfers=transfers,reactions=reactions,source=I.tolist(),source_zero=(I==0).tolist(),D=self.D.tolist(),B=self.B.tolist(),pop=self.pop.tolist(),heat=self.heat.tolist(),mass=self.m.tolist(),source_work=float(source_work),drift_heat=drift_heat,revision=revision,chemical=chemical))
        return dict(gauss=gauss,work=work,defect=float(np.linalg.norm(defect)),drift_heat=drift_heat,revision=revision,chemical=chemical)
