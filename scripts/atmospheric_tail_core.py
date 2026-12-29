"""Regional nonzero diffusion fibres and matrix-free Maxwell for the existing split.
The diffusion certificate is stage-local, not a full nonlinear trajectory bound.
All coefficients and units are inherited synthetic fixtures.
"""
import numpy as np
from scipy.sparse.linalg import LinearOperator, cg
from atmospheric_adaptive_core import AdaptiveReactive
from atmospheric_plasma_core import ReactiveColumn
from atmospheric_heterogeneous_core import LocalMaxwell
from atmospheric_coarse_operator_core import curl_transpose

class MatrixFreeMaxwell(LocalMaxwell):
    def __init__(self,nx,nz,dt):
        ne=nx*(nz+1)+nz*(nx+1)
        super().__init__(nx,nz,dt,np.ones(ne),[])
        self.matvecs=0;self.iterations=0
    def midpoint(self,E,B,I,sigma,step_budget=0.):
        E,B,I,sigma=map(lambda v:np.asarray(v,float),(E,B,I,sigma));m=self.mass;h=self.h
        if np.any(sigma!=0) or step_budget!=0:raise ValueError('reactive split handles conductivity as species transport')
        if m.shape!=(self.ne,) or E.shape!=(self.ne,) or I.shape!=(self.ne,) or B.shape!=(self.nf,) or not all(np.all(np.isfinite(x)) for x in (m,E,B,I)) or np.any(m<=0):raise ValueError('invalid state')
        def ct(b):return curl_transpose(b.reshape(self.nz,self.nx))
        def apply(x):
            self.matvecs+=1
            return m*x+h*h*ct(self.curl(x))
        rhs=m*E+h*ct(B)-I/2
        op=LinearOperator((self.ne,self.ne),matvec=apply,dtype=float)
        pre=LinearOperator((self.ne,self.ne),matvec=self.base,dtype=float)
        def count(x):self.iterations+=1
        em,info=cg(op,rhs,x0=self.base(rhs),M=pre,rtol=2e-14,atol=1e-15,maxiter=max(20,2*self.ne),callback=count)
        en=2*em-E;bn=B-self.dt*self.curl(em).ravel()
        defect=m*(en-E)-self.dt*ct((B+bn)/2)+I
        bound=float(np.linalg.norm(defect/np.sqrt(m)))
        if info!=0 or not np.isfinite(bound) or bound>1e-11*(1+np.linalg.norm(rhs)):raise ValueError('matrix-free midpoint residual refused')
        return en,bn,dict(mid=em,conduction=np.zeros(self.ne),heat=0.,bound=0.,algebra_bound=bound)

class RegionalTailReactive(AdaptiveReactive):
    def __init__(self,nx,nz,G,C,seeds,dt,*,budget=0.,tile=3,diffusion=.15):
        super().__init__(nx,nz,G,C,seeds,dt,adaptive=False,diffusion=diffusion)
        if tile<1 or int(tile)!=tile or not np.isfinite(budget) or budget<0 or dt*diffusion>1:raise ValueError('invalid regional parameters')
        self.solver=MatrixFreeMaxwell(nx,nz,dt);self.budget=budget;self.tile=tile
        v=np.arange(self.nv);keys=np.c_[v%(nx+1)//tile,v//(nx+1)//tile]
        _,self.region=np.unique(keys,axis=0,return_inverse=True);self.groups=[np.flatnonzero(self.region==i) for i in range(self.region.max()+1)]
        a,b=self.ends.T;self.internal=np.where(self.region[a]==self.region[b],self.region[a],-1)
        self.interior=[np.flatnonzero(self.internal==i) for i in range(len(self.groups))]
        self._schedule=None;self.diff_visits=0;self.refused=0;self.certificates=[]
    def transport_edges(self):
        if self._schedule is not None:
            for i in self._schedule:self.diff_visits+=1;yield int(i)
        else:yield from super().transport_edges()
    def _margin(self):
        # Every diffusion edge visits each charged species once. With alpha<=1,
        # each transfer is <= alpha times the global species inventory.
        # m>=1, sum of |delta m| <= amount (degree <=4 on rectangular mesh).
        alpha=self.dt*self.diffusion;N=float(self.pop[:,1:].sum());d=float(np.max(abs(self.D)))+alpha*N
        degree=max(map(len,self.incident));cost=degree*alpha*N*(d+.5*d*d)
        return float(self.heat.min())-cost
    def diffuse(self):
        alpha=self.dt*self.diffusion;initial=self.pop.copy();margin=self._margin()
        # Whole coarse-region means are retained; internal fluxes cancel in the
        # regional totals. Candidate regions ranked by a same-state initial bound.
        spread=np.array([np.ptp(initial[g,1:],axis=0) for g in self.groups]);N=initial[:,1:].sum(axis=0)
        count=np.array(list(map(len,self.interior)));score=2*alpha*count*spread.sum(axis=1)
        chosen=np.zeros(len(count),bool);used=0.
        if self.budget>0 and margin>0:
            for j in np.argsort(score,kind='stable'):
                if count[j] and used+score[j]<=self.budget*.5:chosen[j]=True;used+=score[j]
        snapshots=(self.pop.copy(),self.D.copy(),self.m.copy(),self.heat.copy())
        def sweep(mask):
            skip=np.zeros(self.ne,bool)
            for j in np.flatnonzero(mask):skip[self.interior[j]]=True
            self._schedule=np.flatnonzero(~skip)
            try:records,err=super(RegionalTailReactive,self).diffuse()
            finally:self._schedule=None
            # Bound every omitted chronological proposal by initial regional
            # spread plus total variation of the admitted node changes.
            variation=np.zeros_like(spread); admitted_defect=0.
            for ev in records:
                _,sp,donor,recv,proposal,extent,residual,*_=ev
                variation[self.region[donor],sp-1]+=abs(extent)
                variation[self.region[recv],sp-1]+=abs(extent)
                admitted_defect+=2*abs(residual)
            bound=float(2*alpha*np.sum(count[mask,None]*np.minimum(N,spread[mask]+variation[mask]))+admitted_defect)
            return records,err,bound,skip,variation
        records,err,bound,skip,variation=sweep(chosen)
        if np.any(chosen) and bound>self.budget:
            self.refused+=1
            self.pop,self.D,self.m,self.heat=(x.copy() for x in snapshots)
            chosen[:]=False;records,err,bound,skip,variation=sweep(chosen)
        # Full sweep on refusal is exact even if energy limiting is active.
        certificate=dict(bound=bound if np.any(skip) else 0.,margin=margin,closed=np.flatnonzero(chosen).tolist(),skipped=int(skip.sum()),skipped_edges=np.flatnonzero(skip).tolist(),regional_inventory_before=[initial[g,1:].sum(axis=0).tolist() for g in self.groups],regional_inventory_after=[self.pop[g,1:].sum(axis=0).tolist() for g in self.groups],regional_spread=spread.tolist(),regional_variation=variation.tolist())
        # Full diffusion-stage bound in l1 on populations, displacement,
        # Hodge and heat. B is the population bound; F bounds the sum of
        # differences of signed transfers. B field is unchanged by diffusion.
        B=certificate['bound'];F=B*(.5+alpha*self.ne)
        d=float(np.max(abs(snapshots[1])))+alpha*float(N.sum());degree=max(map(len,self.incident));H=degree*B/8
        K=d+.5*d*d;Q=K*F+alpha*float(N.sum())*self.ne*(1+d)*(F+d*H)
        certificate.update(displacement_bound=F,hodge_bound=H,heat_bound=Q,full_stage_bound=B+F+H+Q)
        self.certificates.append(certificate)
        return records,err
    def step(self,I,t,react=True,drift=True):
        old=self.total();diff,err=self.diffuse();r=ReactiveColumn.step(self,I,t,react,drift)
        rec=self.trace[-1];rec['diffusion']=diff;rec['diffusion_certificate']=self.certificates[-1];rec['diffusion_energy_error']=err
        r['combined_work']=self.total()-old-rec['source_work'];return r
