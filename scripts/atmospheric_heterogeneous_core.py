"""Localized material correction to normalized rectangular compatible Maxwell.
Fixed positive diagonal electric Hodge, unit magnetic Hodge, time-varying
nonnegative conductivity on declared support. No SI or nonlinear plasma claim.
"""
import numpy as np
from scipy.fft import dstn,idstn
from atmospheric_coarse_operator_core import curl_transpose

class LocalMaxwell:
    def __init__(self,nx,nz,dt,mass,support,green=None):
        self.nx,self.nz,self.dt=nx,nz,dt; self.h=dt/2
        self.ne=nx*(nz+1)+nz*(nx+1); self.nf=nx*nz
        self.mass=np.array(mass,float); self.support=np.asarray(support,int)
        if nx<=0 or nz<=0 or not np.isfinite(dt) or dt<=0 or self.mass.shape!=(self.ne,) or not np.all(np.isfinite(self.mass)) or np.any(self.mass<=0): raise ValueError('invalid Hodge')
        if len(np.unique(self.support))!=len(self.support) or np.any(self.support<0) or np.any(self.support>=self.ne): raise ValueError('invalid support')
        self.outside=np.ones(self.ne,bool); self.outside[self.support]=False
        if np.any(self.mass[self.outside]!=1): raise ValueError('undeclared material')
        k=np.arange(1,nx+1); l=np.arange(1,nz+1)
        self.den=1+self.h**2*(4*np.sin(np.pi*k/(2*(nx+1)))**2+4*np.sin(np.pi*l[:,None]/(2*(nz+1)))**2)
        self.transforms=0; self.local_solves=0; self.local_dimensions=0; self.cubic_proxy=0
        self.approx_green=green is not None
        # Acquire only the support-to-support Green block, not a global inverse.
        if green is None:
            self.green=np.empty((len(self.support),len(self.support)))
            for i,s in enumerate(self.support):
                q=np.zeros(self.ne);q[s]=1;self.green[:,i]=self.base(q)[self.support]
        else:
            self.green=np.asarray(green,float).copy()
            if self.green.shape!=(len(self.support),len(self.support)) or not np.all(np.isfinite(self.green)): raise ValueError("invalid supplied Green block")
    def curl(self,e):
        ex=e[:self.nx*(self.nz+1)].reshape(self.nz+1,self.nx)
        ez=e[self.nx*(self.nz+1):].reshape(self.nz,self.nx+1)
        return ex[:-1]-ex[1:]+ez[:,1:]-ez[:,:-1]
    def base(self,v):
        self.transforms+=1
        return v-self.h**2*curl_transpose(idstn(dstn(self.curl(v),type=1,norm='ortho')/self.den,type=1,norm='ortho'))
    def midpoint(self,E,B,I,sigma,step_budget=0.):
        """Greedy local reopening; exact admitted model, real-arithmetic defect bound.
        All dielectric corrections mandatory; conductivity may be omitted only
        if the a posteriori full-target defect fits step_budget.
        """
        sigma=np.asarray(sigma,float)
        if sigma.shape!=(self.ne,) or not np.all(np.isfinite(sigma)) or np.any(sigma<0) or np.any(sigma[self.outside]!=0) or not np.isfinite(step_budget) or step_budget<0: raise ValueError('invalid conductivity/budget')
        E,B,I=map(lambda v:np.asarray(v,float),(E,B,I))
        if E.shape!=(self.ne,) or B.shape!=(self.nf,) or I.shape!=(self.ne,) or not all(np.all(np.isfinite(v)) for v in (E,B,I)): raise ValueError('invalid field/source state')
        s=self.support; h=self.h; m=self.mass
        y=self.base(m*E+h*curl_transpose(B.reshape(self.nz,self.nx))-I/2)
        mask=(m[s]!=1)|(sigma[s]>0 if step_budget==0 else False)
        while True:
            ix=np.flatnonzero(mask); d=m[s[ix]]-1+h*sigma[s[ix]]
            if len(ix):
                self.local_solves+=1;self.local_dimensions+=len(ix);self.cubic_proxy+=len(ix)**3
                z=np.linalg.solve(np.eye(len(ix))+self.green[np.ix_(ix,ix)]*d[None,:],y[s[ix]])
                local=y[s]-self.green[:,ix]@(d*z)
            else: local=y[s].copy();z=np.empty(0)
            omitted=np.where(mask,0.,sigma[s]); residual=self.dt*omitted*local/np.sqrt(m[s]); bound=float(np.linalg.norm(residual))
            if bound<=step_budget or not np.any(omitted): break
            # Batched admission: predicted remaining squared defect, then
            # re-evaluate the actual coupled local field before accepting.
            remaining=bound**2
            for j in np.argsort(-abs(residual),kind='stable'):
                if mask[j] or omitted[j]==0: continue
                mask[j]=True;remaining-=residual[j]**2
                if remaining<=step_budget**2: break
        q=np.zeros(self.ne);q[s[ix]]=d*z
        em=y-self.base(q) if len(ix) else y
        admitted=np.zeros(self.ne);admitted[s[mask]]=sigma[s[mask]]
        En=2*em-E;Bn=B-self.dt*self.curl(em).ravel()
        impulse=self.dt*admitted*em
        algebra_bound=0.
        if self.approx_green:
            # The polynomial Green block is not exact. Independently check the
            # admitted midpoint equation, using the original sparse curl stencil.
            defect=m*(En-E)-self.dt*curl_transpose(((B+Bn)/2).reshape(self.nz,self.nx))+I+impulse
            algebra_bound=float(np.linalg.norm(defect/np.sqrt(m)))
            if not np.isfinite(algebra_bound) or algebra_bound>1e-11*(1+np.linalg.norm(np.sqrt(m)*E)+np.linalg.norm(B)+np.linalg.norm(I/np.sqrt(m))):
                raise ValueError('approximate Green block midpoint defect exceeds numerical tolerance')
        return En,Bn,dict(mid=em,conduction=impulse,mask=mask.copy(),bound=bound,algebra_bound=algebra_bound,omitted=sigma-admitted,heat=float(em@impulse))
