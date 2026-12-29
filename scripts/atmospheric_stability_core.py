"""Real-arithmetic, same-source perturbation bounds for the existing normalized split.
P=population L1, W=Euclidean (D,B), H=thermal L1; Hodge is derived.
Refuse unless sufficient no-limiter and contraction margins hold for BOTH states.
No outward rounding, no full reference used in admission; not a physical discharge bound.
"""
from dataclasses import dataclass, asdict
import math
import numpy as np
from atmospheric_tail_core import MatrixFreeMaxwell

@dataclass(frozen=True)
class Radius:
    P: float=0.
    W: float=0.
    H: float=0.
    def total(self): return self.P+self.W+self.H

class Refused(ValueError): pass

def require(ok, message):
    if not ok: raise Refused(message)

def geometric_flux(rate, degree, inventory):
    q=rate*degree
    require(0<=q<1, 'chronological transfer majorant not contractive')
    return q*inventory/(1-q)

def heat_error(r, F, d, extent_total, pop_growth, K):
    # K bounds cost slope along the physical path; (1+d)(deltaD+d deltaM)
    # bounds its variation with the starting state. Sum over both paths.
    return r.H+K*F+extent_total*(1+d)*(r.W+F+d*(r.P+pop_growth*F)/8)

def diffusion_radius(a, r, cert):
    degree=max(map(len,a.incident)); alpha=a.dt*a.diffusion
    N=float(a.pop[:,1:].sum())+r.P
    d=float(np.max(abs(a.D)))+r.W+alpha*N
    K=d+d*d/2
    T=geometric_flux(alpha,degree,N)
    require(float(a.heat.min())-r.H>K*degree*alpha*N, 'diffusion energy margin')
    F=geometric_flux(alpha,degree,r.P)
    # Unrestricted pair diffusion is population L1 nonexpansive at every prefix.
    H=heat_error(r,F,d,2*T,0,K)
    return Radius(r.P+cert['bound'],r.W+F+cert['displacement_bound'],H+cert['heat_bound'])

class RecordingMaxwell(MatrixFreeMaxwell):
    def midpoint(self,E,B,I,sigma,step_budget=0.):
        en,bn,out=super().midpoint(E,B,I,sigma,step_budget)
        D=self.mass*E;Dn=self.mass*en
        residual_D=Dn-D-self.dt*self.curl_transpose_for_test((B+bn)/2)+I
        residual_B=bn-B+self.dt*self.curl((D+Dn)/(2*self.mass)).ravel()
        self.record=(D.copy(),Dn.copy(),B.copy(),bn.copy(),float(np.linalg.norm(np.r_[residual_D,residual_B])))
        return en,bn,out
    def curl_transpose_for_test(self,b):
        from atmospheric_coarse_operator_core import curl_transpose
        return curl_transpose(b.reshape(self.nz,self.nx))

def maxwell_radius(a,r,record,postdiff_pop):
    D,Dn,_,_,residual=record
    N=float(postdiff_pop[:,1:].sum())+r.P
    degree=max(map(len,a.incident)); c=float(np.sqrt(np.max(np.sum(abs(a.C),axis=0))*np.max(np.sum(abs(a.C),axis=1))))
    Mmax=1+N/8
    forcing=a.dt*c*float(np.max(abs((D+Dn)/2)))*degree*r.P/8
    # Passive midpoint is contractive in the true frozen-Hodge energy norm.
    # Use Euclidean input, then lift back from true weighted norm.
    return Radius(r.P,math.sqrt(Mmax)*(r.W+forcing+residual),r.H)

def drift_radius(a,r,postdiff_pop,Dn,postdiff_heat):
    degree=max(map(len,a.incident)); k=a.dt*.35
    N=float(postdiff_pop[:,1:].sum())+r.P
    d=float(np.max(abs(Dn)))+r.W; K=d+d*d/2
    require(k*N<1 and k*d<1,'drift donor/displacement caps may activate')
    T=geometric_flux(k*d,degree,N)
    require(float(postdiff_heat.min())-r.H>K*T,'drift energy margin')
    # For each species and oriented edge h=k[ (zD)+ p_a - (-zD)+ p_b ]/m.
    # Total exposure of populations to all edge events <= degree*(N+T).
    # Error exposure <= degree*(P+2F), since each event changes two endpoints.
    A=k*degree*d; J=k*degree*(N+T)
    q=2*A+J*(1+d/4)
    require(q<1,'drift flux-error feedback majorant')
    F=(A*r.P+J*(r.W+d*r.P/8))/(1-q)
    return Radius(r.P+2*F,r.W+F,heat_error(r,F,d,2*T,2,K)), dict(T=T,F=F,q=q)

def reaction_radius(a,r,postdrift_pop,postdrift_D,postdrift_heat):
    # Each node is visited once, with four fixed channels. Field magnitude is
    # evaluated at the start of its reaction-node event (held across channels).
    dt=a.dt; N=float(postdrift_pop[:,1:].sum())+r.P
    n0=float(postdrift_pop[:,0].max())+r.P
    Nplus=N*(1+2*dt*.03*n0)
    nmax=n0+2*Nplus
    d=float(np.max(abs(postdrift_D)))+r.W
    K=.8+d*d/2
    T=dt*(.11*nmax*Nplus+.18*Nplus*Nplus)
    require(float(postdrift_heat.min())-r.H>K*T,'reaction energy margin')
    # |d/dF [F²/(1+F²)]| <= 1, m>=1; each channel uses two populations.
    A=dt*(.11*nmax+.18*Nplus) # common coefficient >= each factor
    J=dt*.03*nmax*Nplus
    # each of the 4 channels contributes at most 4 to population L1 per extent
    q=4*A+J*d/2
    require(q<1,'reaction flux-error feedback majorant')
    F=(A*r.P+J*(r.W+d*r.P/8))/(1-q)
    # D is unchanged by reactions; the field derivative uses only Hodge revision.
    H=r.H+K*F+2*T*(d*r.W+d*d*(r.P+4*F)/8)
    return Radius(r.P+4*F,r.W,H),dict(T=T,F=F,q=q)

from atmospheric_tail_core import RegionalTailReactive
from atmospheric_plasma_core import ReactiveColumn

class StabilityReactive(RegionalTailReactive):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs)
        self.solver=RecordingMaxwell(self.nx,self.nz,self.dt)
        self.radius=Radius();self.stability=[]
    def after_drift(self):
        self.postdrift=(self.pop.copy(),self.D.copy(),self.heat.copy())
    def step(self,I,t,react=True,drift=True):
        if not react or not drift: raise ValueError('certificate targets enabled canonical split')
        old=self.total();start=(self.pop.copy(),self.D.copy(),self.heat.copy())
        diff,err=self.diffuse();cert=self.certificates[-1]
        postdiff=(self.pop.copy(),self.heat.copy());r=ReactiveColumn.step(self,I,t)
        rec=self.trace[-1];rec['diffusion']=diff;rec['diffusion_certificate']=cert
        r['combined_work']=self.total()-old-rec['source_work']
        if self.radius is not None:
            # diffusion_radius uses the true start of the approximate step.
            from types import SimpleNamespace
            before=SimpleNamespace(pop=start[0],D=start[1],heat=start[2],incident=self.incident,dt=self.dt,diffusion=self.diffusion)
            try:
                rd=diffusion_radius(before,self.radius,cert)
                rm=maxwell_radius(self,rd,self.solver.record,postdiff[0])
                rv,dr=drift_radius(self,rm,postdiff[0],self.solver.record[1],postdiff[1])
                try:rr,re=reaction_radius(self,rv,*self.postdrift)
                except Refused:
                    from atmospheric_reaction_tube import reaction_tube
                    rr,re=reaction_tube(self,rv,*self.postdrift,rec['reactions'])
                self.radius=rr; self.stability.append(dict(tick=t,diffusion=asdict(rd),maxwell=asdict(rm),drift=asdict(rv),reaction=asdict(rr),drift_majorant=dr,reaction_majorant=re))
            except Refused as exc:
                self.radius=None;self.stability.append(dict(tick=t,refusal=str(exc)))
        return r
