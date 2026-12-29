"""Antipodal offset factorization of the existing synthetic photon kernel.
Aggregate queue entries use source=-2; original source history is the emission ledger.
Positive shift sums preserve exact zero support (apart from underflow).
"""
import math
import numpy as np
from atmospheric_photo_core import PhotoReactive

class DirectionalRoutes:
    def __init__(self,nx,nz,dt,length=2.,speed=20.,absorb=(.8,.4)):
        if nx<1 or nz<1 or not all(np.isfinite(x) and x>0 for x in (dt,length,speed)) or len(absorb)!=2 or not all(0<=x<=1 for x in absorb):raise ValueError('invalid routes')
        self.shape=(nz+1,nx+1);self.absorb=np.array(absorb);self.pairs=[];self.norm=np.zeros(self.shape);self.shells={}
        for dz in range(0,nz+1):
            for dx in range(-nx,nx+1):
                if dz==0 and dx<=0:continue
                d=math.hypot(dx,dz);w=math.exp(-d/length)/(1+d);delay=max(1,math.ceil(d/(speed*dt)))
                a=(slice(max(0,-dz),min(nz+1,nz+1-dz)),slice(max(0,-dx),min(nx+1,nx+1-dx)))
                b=(slice(max(0,dz),min(nz+1,nz+1+dz)),slice(max(0,dx),min(nx+1,nx+1+dx)))
                self.pairs.append((dx,dz,delay,w,a,b));self.norm[a]+=w;self.norm[b]+=w
                shell=self.shells.setdefault(delay,np.zeros(self.shape));shell[a]+=w;shell[b]+=w
        self.escape_delay=max(1,math.ceil(math.hypot(nx,nz)/(speed*dt)))
        self.delay_mass=[{t:float(f*np.max(s/self.norm)) for t,s in self.shells.items()} for f in self.absorb]
        self.shift_calls=0
    def transfer(self,emission):
        e=np.asarray(emission,float).reshape(*self.shape,2)
        if np.any(e<0) or not np.all(np.isfinite(e)):raise ValueError('invalid emission')
        src=e/self.norm[:,:,None]*self.absorb;out={t:np.zeros_like(e) for t in self.shells}
        if np.any(src):
            for dx,dz,t,w,a,b in self.pairs:
                out[t][b]+=w*src[a];out[t][a]+=w*src[b];self.shift_calls+=2
        return {t:v.reshape(-1,2) for t,v in out.items()},e.sum(axis=(0,1))*(1-self.absorb)
    def reopen(self,source,channel,energy):
        z,x=divmod(source,self.shape[1]);nz,nx=self.shape
        for dx,dz,t,w,_,_ in self.pairs:
            for sign in (-1,1):
                xx,zz=x+sign*dx,z+sign*dz
                if 0<=xx<nx and 0<=zz<nz:
                    yield zz*nx+xx,t,float(energy*self.absorb[channel]*w/self.norm[z,x])
        yield -1,self.escape_delay,float(energy*(1-self.absorb[channel]))

class DirectionalPhoto(PhotoReactive):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,route_factory=DirectionalRoutes,**kwargs)
        self.max_pending=0
    def emit(self,t,impact):
        total_yield=float(self.yield_energy.sum());records=[];emissions=np.zeros((self.nv,2))
        for src,x in enumerate(impact):
            proposed=total_yield*x;admitted=min(proposed,self.heat[src]);self.heat[src]-=admitted
            parts=admitted*self.yield_energy/total_yield if total_yield else np.zeros(2)
            emissions[src]=parts;records.append([src,float(x),float(proposed),float(admitted),float(proposed-admitted),parts.tolist(),bool(admitted==0)])
        self.queue_emissions(t,emissions)
        return records
    def queue_emissions(self,t,emissions):
        if not np.any(emissions):return
        arrival,escape=self.routes.transfer(emissions)
        for delay in sorted(set(arrival)|{self.routes.escape_delay}):
            a=arrival.get(delay,np.zeros_like(emissions));b=escape.copy() if delay==self.routes.escape_delay else np.zeros(2)
            for src,dst,k,e in self.queue.get(t+delay,[]):
                if dst<0:b[k]+=e
                else:a[dst,k]+=e
            self.queue[t+delay]=[[-2,int(v),int(k),float(a[v,k])] for v,k in zip(*np.nonzero(a))]+[[-2,-1,k,float(e)] for k,e in enumerate(b) if e!=0]
        self.max_pending=max(self.max_pending,sum(map(len,self.queue.values())))
