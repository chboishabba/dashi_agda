"""Conservative local mean-electron-energy fixture on the original Maxwell split.
Normalized illustrative rates, not BOLSIG+ data or a calibrated air model.
No old nonlinear certificate is transferred to the new constitutive law.
"""
import numpy as np
from atmospheric_directional_photo import DirectionalPhoto

class ElectronEnergyPhoto(DirectionalPhoto):
    def __init__(self,*args,seed_mean=1.,relaxation=.2,excitation=.1,**kwargs):
        if kwargs.get('budget',0)!=0: raise ValueError('energy moment has no regional omission certificate')
        if not all(np.isfinite(v) and v>=0 for v in (seed_mean,relaxation,excitation)): raise ValueError('invalid energy coefficients')
        super().__init__(*args,**kwargs)
        self.electron_energy=seed_mean*self.pop[:,2]
        if np.any(self.electron_energy>self.heat): raise ValueError('initial electron store not funded')
        self.heat-=self.electron_energy
        self.relaxation=relaxation;self.excitation=excitation;self.energy_events=[]
        self.radius=None
    def total(self):
        return super().total()+float(self.electron_energy.sum())
    def mean(self,v):
        return self.electron_energy[v]/self.pop[v,2] if self.pop[v,2]>0 else 0.
    def transport_energy(self,sp,donor,recv,amount,old_donor,work,stage):
        if sp!=2:return
        carried=self.electron_energy[donor]*(amount/old_donor) if old_donor>0 else 0.
        self.electron_energy[donor]-=carried;self.electron_energy[recv]+=carried
        # The original drift ledger credits field work to neutral heat at donor.
        # Redirect that same work, once, to the arriving electrons.
        gain=max(0.,work) if stage=='drift' and amount>0 else 0.
        self.heat[donor]-=gain;self.electron_energy[recv]+=gain
        self.energy_events.append((stage,int(donor),int(recv),float(amount),float(carried),float(gain)))
    def reaction_rates(self,v,field):
        n,p,e,a=self.pop[v];w=self.electron_energy[v];f=w/(e+w) if e+w>0 else 0.
        # Saturating illustrative mean-energy closure, not physical cross sections.
        return [.03*n*e*f,.08*n*e*(1-f),.12*p*e,.06*p*a]
    def reaction_budget(self,v,k):
        return self.electron_energy[v] if k==0 else self.heat[v]
    def reaction_energy(self,v,k,extent,oldpop,cost):
        released=0.
        if k==0:self.electron_energy[v]-=cost
        else:
            self.heat[v]-=cost
            if k in (1,2) and oldpop[2]>0:
                released=self.electron_energy[v]*(extent/oldpop[2]);self.electron_energy[v]-=released;self.heat[v]+=released
        self.energy_events.append(('reaction',int(v),k,float(extent),float(cost),float(released)))
    def arrivals(self,t):
        packets,arr,events,escape=super().arrivals(t)
        for v,uv,vis,x,_,_,_ in events:
            # New electron receives the excess of a unit ionizing photon above .8 chemical store.
            gain=.2*x;self.heat[v]-=gain;self.electron_energy[v]+=gain
            self.energy_events.append(('absorption',v,float(x),float(gain)))
        return packets,arr,events,escape
    def emit(self,t,impact):
        # Source is actual excitation energy, not impact-ionization extent.
        w=self.electron_energy;e=self.pop[:,2]
        f=np.divide(w,e+w,out=np.zeros(self.nv),where=e+w>0)
        proposed=self.dt*self.excitation*self.pop[:,0]*e*f
        Y=float(self.yield_energy.sum());proposed=proposed if Y else np.zeros_like(proposed)
        admitted=np.minimum(proposed,w);self.electron_energy-=admitted
        emissions=admitted[:,None]*self.yield_energy[None,:]/Y if Y else np.zeros((self.nv,2))
        records=[[v,float(proposed[v]),float(proposed[v]),float(admitted[v]),float(proposed[v]-admitted[v]),emissions[v].tolist(),bool(admitted[v]==0)] for v in range(self.nv)]
        self.queue_emissions(t,emissions)
        # Elastic energy relaxation is separately credited to neutral heat.
        cooling=self.electron_energy*(-np.expm1(-self.dt*self.relaxation*self.pop[:,0]));self.electron_energy-=cooling;self.heat+=cooling
        self.energy_events.append(('cooling',cooling.tolist()))
        return records
    def step(self,I,t,react=True,drift=True,certify=False):
        if certify:raise ValueError('new moment closure requires a new stability certificate')
        self.energy_events=[];r=super().step(I,t,react,drift,certify=False)
        if np.min(self.electron_energy)<-1e-13 or np.min(self.heat)<-1e-13:raise ValueError('negative energy store')
        if np.any((self.pop[:,2]==0)&(self.electron_energy>1e-13)):raise ValueError('energy without electrons')
        self.trace[-1]['electron_energy']=self.electron_energy.tolist();self.trace[-1]['neutral_heat_after_radiation']=self.heat.tolist();self.trace[-1]['electron_events']=self.energy_events
        return r
