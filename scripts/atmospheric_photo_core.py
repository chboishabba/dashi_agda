"""Delayed, normalized positive photon transport on the existing reactive carrier.
Prior physical mechanism: Zheleznyak et al. (1982), reviewed by Nijdam et al.
(2020). This is a synthetic finite energy-funded kernel, not their calibrated
3D air absorption law, nor a physical electron-energy/optical spectrum model.
"""
import math
from dataclasses import asdict
import numpy as np
from atmospheric_stability_core import StabilityReactive, Radius
from atmospheric_tail_core import RegionalTailReactive

class PhotonRoutes:
    def __init__(self,nx,nz,dt,length=2.,speed=20.,absorb=(.8,.4)):
        if nx<1 or nz<1 or not all(np.isfinite(x) and x>0 for x in (dt,length,speed)) or not all(0<=x<=1 for x in absorb):raise ValueError('invalid photon route parameters')
        v=np.arange((nx+1)*(nz+1));xy=np.c_[v%(nx+1),v//(nx+1)];self.routes=[]
        for i,p in enumerate(xy):
            d=np.linalg.norm(xy-p,axis=1);w=np.exp(-d/length)/(1+d);w[i]=0.;w/=w.sum()
            self.routes.append(tuple(tuple((int(j),int(max(1,math.ceil(d[j]/(speed*dt)))),float(f*w[j])) for j in range(len(v)) if w[j]>0 and f>0) for f in absorb))
        self.escape_delay=max(1,math.ceil(np.hypot(nx,nz)/(speed*dt)))
        # Positive source-owned delay-bin weights; bound each arrival without
        # reusing all previously emitted (including escaped) error every tick.
        self.delay_mass=[{} for _ in absorb]
        for row in self.routes:
            for k,routes in enumerate(row):
                bins={}
                for dst,delay,w in routes:bins[delay]=bins.get(delay,0.)+w
                for delay,w in bins.items():self.delay_mass[k][delay]=max(self.delay_mass[k].get(delay,0.),w)

class PhotoReactive(StabilityReactive):
    """Base solver's total() is material+EM; combined_total adds radiation and escape.
    Positive photon energy per ionizing pair =1, chemical cost=.8; remaining
    photon energy and released dielectric storage heat the receiver.
    """
    def __init__(self,*args,photo=True,yield_energy=(.3,.2),route_factory=PhotonRoutes,**kwargs):
        super().__init__(*args,**kwargs)
        if len(yield_energy)!=2 or not all(np.isfinite(x) and x>=0 for x in yield_energy):raise ValueError('invalid photon energy yields')
        self.photo=photo;self.yield_energy=np.array(yield_energy,float) if photo else np.zeros(2)
        self.routes=route_factory(self.nx,self.nz,self.dt);self.queue={};self.escaped=0.;self.phototrace=[];self.photon_radius=0.;self.photo_bounds=[];self.arrival_radius={}
    def combined_total(self):return self.total()+self.escaped+sum(p[3] for packets in self.queue.values() for p in packets)
    def arrivals(self,t):
        packets=self.queue.pop(t,[]);arr=np.zeros((self.nv,2));escape=0.
        for src,dst,k,e in packets:
            if dst<0:escape+=e
            else:arr[dst,k]+=e
        self.escaped+=escape
        events=[]
        for v,(uv,vis) in enumerate(arr):
            x=min(uv,self.pop[v,0]);edges=self.incident[v];m0=self.m[edges].copy()
            self.pop[v,0]-=x;self.pop[v,1]+=x;self.pop[v,2]+=x
            m1=self.local_mass(edges);rev=float(np.sum(self.D[edges]**2*(m0-m1)/(m0*m1))/2)
            self.m[edges]=m1;self.heat[v]+=uv+vis-.8*x-rev
            events.append([v,float(uv),float(vis),float(x),float(uv-x),float(rev),bool(x==0)])
        return packets,arr,events,escape
    def emit(self,t,impact):
        records=[];total_yield=float(self.yield_energy.sum())
        for src,x in enumerate(impact):
            proposed=total_yield*x;admitted=min(proposed,self.heat[src]);self.heat[src]-=admitted
            parts=admitted*self.yield_energy/total_yield if total_yield else np.zeros(2)
            records.append([src,float(x),float(proposed),float(admitted),float(proposed-admitted),parts.tolist(),bool(admitted==0)])
            for k,e in enumerate(parts):
                if e==0:continue
                routes=self.routes.routes[src][k];delivered=0.
                for dst,delay,w in routes:
                    value=float(e*w);delivered+=value
                    self.queue.setdefault(t+delay,[]).append([src,dst,k,value])
                self.queue.setdefault(t+self.routes.escape_delay,[]).append([src,-1,k,max(0.,float(e-delivered))])
        return records
    def step(self,I,t,react=True,drift=True,certify=True):
        before=self.combined_total();start_pop=self.pop.copy();start_D=self.D.copy();old_radius=self.radius
        packets,arr,events,escape=self.arrivals(t)
        # The radius of the delayed queue includes pending and escaped energy.
        # Arrival projection cannot increase it. Keep old radius conservatively
        # for the remaining queue rather than subtracting a guessed error.
        if certify and self.radius is not None:
            r=self.radius;bins=self.arrival_radius.pop(t,np.zeros(2));Q=min(self.photon_radius,float(bins.sum()));Quv=min(Q,float(bins[0]));U=float(arr[:,0].sum());d=float(np.max(abs(start_D)))+r.W
            # If neutral donor is sufficient throughout both input tubes, the
            # pair extent is exactly the arriving UV energy (one unit per pair).
            no_cap=bool(np.all(start_pop[:,0]-r.P>=arr[:,0]+Quv))
            X=Quv if no_cap else r.P+Quv
            P=r.P+3*X; T=2*U+Quv; H=r.H+Q+(.8+.5*d*d)*X+T*(d*r.W+d*d*P/8)
            self.radius=Radius(P,r.W,H)
        if certify:
            if not react or not drift:raise ValueError('certificate targets enabled canonical split')
            out=super().step(I,t,react,drift)
        else:
            self.radius=None;out=RegionalTailReactive.step(self,I,t,react,drift)
        impact=np.zeros(self.nv)
        for v,k,proposal,extent,*_ in self.trace[-1]['reactions']:
            if k==0:impact[v]=extent
        heat_before_emit=self.heat.copy();emission=self.emit(t,impact)
        if certify and self.radius is not None:
            r=self.radius;Fr=self.stability[-1]['reaction_majorant']['F'];Y=float(self.yield_energy.sum())
            # If no emitter can exhaust its thermal store in either tube, only
            # the impact reaction extent error contributes to emission error.
            no_cap_emit=bool(np.all(heat_before_emit-r.H>=Y*(impact+Fr)))
            E=Y*Fr if no_cap_emit else Y*Fr+r.H
            self.photon_radius+=E;self.radius=Radius(r.P,r.W,r.H+E)
            if Y:
                for k,frac in enumerate(self.yield_energy/Y):
                    for delay,mass in self.routes.delay_mass[k].items():
                        self.arrival_radius.setdefault(t+delay,np.zeros(2))[k]+=E*frac*mass
            self.photo_bounds.append(dict(tick=t,material=asdict(self.radius),radiation=self.photon_radius,emission_bound=E,arrival_extent_bound=X,arrival_energy_bound=Q,unclipped_arrival=no_cap,unclipped_emission=no_cap_emit))
        self.phototrace.append(dict(tick=t,packets=packets,arrivals=events,escape=escape,emission=emission,queue_energy=sum(p[3] for packets in self.queue.values() for p in packets),escaped=self.escaped))
        out['radiative_work']=self.combined_total()-before-self.trace[-1]['source_work'];return out
