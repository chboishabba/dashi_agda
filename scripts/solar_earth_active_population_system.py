"""W3 whole finite-column excitation/material/field/receiver system.

Reuse PopulationGrid and IncidentGrid unchanged. Per-unit transverse area
in donor normalization; no claim that excited footprint equals capture area.
Cold singly charged pair + neutral reservoir, chemical and thermal stores.
External deposition powers are separate metered ports, not inferred from
incident field absorption. Actual actuator deposition map remains an input.
"""
import numpy as np
from solar_earth_population_transport import PopulationGrid
from solar_earth_incident_port import IncidentGrid

class ActiveColumn:
    def __init__(self,p,z,thermal,total_pairs,ion_energy,heat_capacity,base_T,
                 recombination,cooling,collision_law,Y):
        self.p=p;self.z=np.asarray(z,float).copy()
        self.heat=np.asarray(thermal,float).copy()
        self.total=np.asarray(total_pairs,float)
        self.ion=float(ion_energy);self.C=np.asarray(heat_capacity,float);self.T0=float(base_T)
        self.alpha=np.asarray(recombination,float);self.cool=np.asarray(cooling,float)
        self.collision_law=collision_law;self.Y=tuple(Y)
        n=len(p.n)
        if p.n.shape!=(n,2) or not np.allclose(p.charge[0],-p.charge[1],rtol=1e-12,atol=0) or not np.array_equal(p.n[:,0],p.n[:,1]):
            raise ValueError('neutral pair chart')
        if self.z.shape!=(p.grid.size,) or any(x.shape!=(n,) for x in (self.heat,self.total,self.C,self.alpha,self.cool)):
            raise ValueError('state shape')
        if not all(np.isfinite(x).all() for x in (self.z,self.heat,self.total,self.C,self.alpha,self.cool)) or not np.isfinite([self.ion,self.T0]).all():
            raise ValueError('finite state')
        if np.any(self.heat<0) or np.any(self.total<p.n[:,0]) or self.ion<=0 or np.any(self.C<=0) or self.T0<=0 or np.any(self.alpha<0) or np.any(self.cool<0):
            raise ValueError('material domain')
    def stored(self):
        return float(self.z@self.z/2+self.heat.sum()+self.p.grid.dx*self.ion*self.p.n[:,0].sum())
    def step(self,h,incident,field_drive,natural_deposition,control_deposition,ion_fraction,
             eta_drive=1.,eta_recover=0.,eta_deposition=1.,absorption_ion_fraction=None):
        """One coupled stage with explicit controller electricity and recovery.
        Depositions are energy per cell over this step, not power density.
        ion_fraction is fraction of supplied deposit available to create pairs.
        Unused ionization budget goes to heat; recombination releases stored
        chemical energy into heat (declared model, not fitted chemistry).
        """
        p=self.p;n=len(p.n);dx=p.grid.dx
        nat,ctrl,f=map(lambda x:np.asarray(x,float),(natural_deposition,control_deposition,ion_fraction))
        if any(x.shape!=(n,) for x in (nat,ctrl,f)) or not all(np.isfinite(x).all() for x in (nat,ctrl,f)) or np.any(nat<0) or np.any(ctrl<0) or np.any(f<0) or np.any(f>1):
            raise ValueError('deposition')
        if not np.isfinite(h) or h<=0 or not 0<eta_drive<=1 or not 0<=eta_recover<=1 or not 0<eta_deposition<=1:
            raise ValueError('time/efficiency')
        af=np.zeros(n) if absorption_ion_fraction is None else np.asarray(absorption_ion_fraction,float)
        if af.shape!=(n,) or not np.isfinite(af).all() or np.any(af<0) or np.any(af>1):raise ValueError('absorbed ionization fraction')
        before=self.stored()
        # Current state thermal response determines the transport operator;
        # new thermal/population state feeds back into the next step.
        T=self.T0+self.heat/self.C
        nu=np.asarray(self.collision_law(T,p.n),float)
        if nu.shape!=p.n.shape or not np.isfinite(nu).all() or np.any(nu<0):raise ValueError('collision law')
        p,z,_=p.event(self.z,np.zeros_like(p.n),np.zeros_like(p.n),np.zeros((*p.n.shape,3)),nu=nu)
        # Same full incident/reflected boundary and native spatial material stage.
        model=IncidentGrid(p.grid,h,self.Y)
        # field_drive is a physical normalized electric forcing per cell, fixed spatial support.
        d=np.asarray(field_drive,float)
        if d.shape!=(n,3) or not np.isfinite(d).all():raise ValueError('drive shape')
        u=np.zeros(p.grid.size)
        for k,(sl,_,_) in enumerate(p.grid.local):u[sl.start:sl.start+3]=d[k]
        z,w,features=model.step(z,incident,u)
        I,O,material,load,buy,sell=map(float,w)
        # Donor returns boundary features then one material vector per cell.
        # Only material collisional losses become internal thermal energy.
        heat_by=np.zeros(n);offset=len(features)
        for k in reversed(range(n)):
            dim=p.grid.local[k][0].stop-p.grid.local[k][0].start
            heat_by[k]=features[offset-dim:offset]@features[offset-dim:offset];offset-=dim
        if offset!=16 or abs(heat_by.sum()-material)>1e-9*max(1.,material):
            raise ValueError('donor feature layout')
        # Finite population event; no division by zero; neutral reservoir finite.
        old=p.n[:,0];removed=np.minimum(old,h*self.alpha*old*old)
        available=self.total-old+removed
        supplied=nat+ctrl;created=np.minimum(available,(f*supplied+af*heat_by)/(dx*self.ion))
        p,z,event=p.event(z,np.repeat(removed[:,None],2,axis=1),np.repeat(created[:,None],2,axis=1),np.zeros((*p.n.shape,3)))
        event_heat=event['removed'].sum(axis=1)+event['mixing'].sum(axis=1)
        self.heat+=heat_by+event_heat+supplied-dx*self.ion*(created-removed)
        if np.min(self.heat)<-1e-10:raise ValueError('unpaid chemical creation')
        # Positive bounded cooling into external thermal sink, not useful power.
        cooling=self.heat*(-np.expm1(-h*self.cool/self.C))
        self.heat-=cooling;self.p=p;self.z=z
        # Driver electrical cost includes imperfect recovery and direct
        # deposition conversion; these losses are outside field/thermal stores.
        controller_input=buy/eta_drive+ctrl.sum()/eta_deposition
        recovered=eta_recover*sell
        driver_loss=controller_input-buy-ctrl.sum()+sell-recovered
        delta=self.stored()-before
        residual=I+nat.sum()+controller_input-O-load-recovered-cooling.sum()-driver_loss-delta
        scale=max(1.,abs(I)+nat.sum()+controller_input+abs(delta))
        if abs(residual)>1e-9*scale:raise ValueError(('whole coupled ledger',residual))
        return dict(incident=I,reflected=O,natural_deposition=float(nat.sum()),
                    controller_input=float(controller_input),recovered=float(recovered),
                    useful=load,cooling=float(cooling.sum()),driver_loss=float(driver_loss),
                    storage_delta=delta,residual=float(residual),net_export=float(load+recovered-controller_input),
                    absorbed_material_Ws=heat_by.tolist(),created_pair_density=created.tolist(),
                    pair_density=p.n[:,0].tolist(),temperature=(self.T0+self.heat/self.C).tolist(),
                    physical_admission=False)
    def state(self):
        return dict(field=self.z.copy(),population=self.p.n.copy(),thermal=self.heat.copy())
    def run(self,steps,tolerance=1e-9):
        """Replay same whole system, report actual endpoint residual; do not
        admit density-only return or subtract storage change as useful."""
        first=self.state();rows=[self.step(**step) for step in steps];last=self.state()
        same_shape=first['field'].shape==last['field'].shape
        residual={k:float(np.linalg.norm(last[k]-first[k])) if last[k].shape==first[k].shape else None for k in first}
        restored=same_shape and all(x is not None and x<=tolerance for x in residual.values())
        return dict(rows=rows,restored=restored,endpoint_residual=residual,
                    finite_net_export=sum(r['net_export'] for r in rows),
                    repeatable_net_export=sum(r['net_export'] for r in rows) if restored else None,
                    physical_admission=False)

def fixture():
    def make():
        p=PopulationGrid(1.,[1.],[1.,1.],[1.,2.],[-1.,1.],[[1.,1.],[1.,1.]],
                         [[.2,.3],[.2,.3]],[[0.,0.,1.],[0.,0.,1.]],[0.,.2])
        return ActiveColumn(p,np.zeros(p.grid.size),[0.,0.],[3.,3.],2.,[1.,1.],1.,
                            [.1,.1],[.2,.2],lambda T,n:np.repeat((.1*T)[:,None],2,axis=1),[1.,1.])
    x=make();off=x.step(.1,np.zeros((2,2)),np.zeros((2,3)),[0.,0.],[0.,0.],[.5,.5])
    assert off['useful']==0 and off['net_export']==0
    x=make();a=x.step(.1,np.zeros((2,2)),np.array([[1.,0.,0.],[0.,0.,0.]]),[0.,0.],[.4,0.],[.5,.5],.8,.5,.7)
    assert a['net_export']<=0 and a['pair_density'][0]>1.
    x=make();a=x.step(.1,np.array([[1.,0.],[0.,0.]]),np.zeros((2,3)),[0.,0.],[0.,0.],[.5,.5])
    assert abs(a['residual'])<1e-9 and a['controller_input']==0
    x=make();b=x.step(.1,np.array([[1.,0.],[0.,0.]]),np.zeros((2,3)),[0.,0.],[0.,0.],[0.,0.],absorption_ion_fraction=[1.,1.])
    assert sum(b['created_pair_density'])>0 and b['natural_deposition']==0 and b['controller_input']==0
    print('PASS whole active column charge/chemical/thermal/field/driver ledger and source-off controls',flush=True)
if __name__=='__main__':fixture()
