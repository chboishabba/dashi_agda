"""Analytic directional history derivative on fixed positive material support.
Reuse original material_jvp, reaction_jvp, event_jvp; no finite difference
as derivative. Fixed transport derivative; no support-opening claim.
"""
from copy import deepcopy
import numpy as np
from scipy.linalg import solve
from solar_earth_causal_planetary_mesh import midpoint,finite
from solar_population_event import MASS,CHARGE
from solar_thermal_population_tangent import reaction_jvp,event_jvp
from solar_material_generator_jvp import material_jvp
from solar_earth_planetary_history_inverse import flat
from solar_earth_causal_material_transport import transport_jvp

def midpoint_jvp(x,dx,J,R,C,a,da,dt,dA):
    y,m,b,loss=midpoint(x,J,R,C,a,dt)
    A=J-R-C@C.T;L=np.eye(len(x))-dt*A/2
    dm=solve(L,dx+dt*(dA@m+2*C@da)/2)
    dy=2*dm-dx;db=C.T@dm-da
    return y,m,b,dy,dm,db

def history_jvp(planet,source,deposition,cooling,ddeposition,collision_direction,eta=1.,transport=None):
    """Source and geometry held fixed. collision_direction(T,pop,dT,dpop)
    must give actual derivative of supplied collision law. Positive species
    support only, fixed supplied transport. Same step ordering as actual Planet.step.
    Return signed per-index tangent with primal replay. No global guarantee."""
    p=deepcopy(planet)
    src,D,K,dD=map(finite,(source,deposition,cooling,ddeposition));N=len(src)
    if not N or src.shape!=(N,len(p.tubes)) or D.shape!=(N,p.n) or K.shape!=D.shape or dD.shape!=D.shape or np.any(D<0) or np.any(K<0) or np.any((D==0)&(dD<0)) or not 0<eta<=1:raise ValueError('direction chart')
    maps=[None]*N if transport is None else list(transport)
    if len(maps)!=N:raise ValueError('transport history')
    dx=np.zeros_like(p.x);dz=[np.zeros_like(z) for z in p.z]
    dd=np.zeros_like(p.down);du=np.zeros_like(p.up);dn=np.zeros_like(p.pop);dpool=np.zeros_like(p.pool);dh=np.zeros_like(p.heat);dq=np.zeros_like(p.charge)
    def tangent():return [dx.copy(),*map(np.copy,dz),dd.copy(),du.copy(),dn.copy(),dpool.copy(),dh.copy(),dq.copy(),np.zeros_like(p.magnetic_divergence)]
    states=[p.state()];tangents=[tangent()];rows=[]
    for k in range(N):
        if np.any(p.pop<=0):raise ValueError('support-opening/zero stratum needs separate amplitude chart')
        T=p.base+p.heat/p.cap;dT=dh/p.cap
        nu=p.collision_law(T,p.pop);dnu=finite(collision_direction(T,p.pop,dT,dn))
        model=p.build();J,R=model['exchange'],model['loss']
        d=material_jvp(model,p.vol,p.pop*CHARGE**2/MASS,nu,dn*CHARGE**2/MASS,dnu)
        zz=[];dzz=[];launch=[];dlaunch=[]
        for i,(j,r,c) in enumerate(p.tubes):
            z,m,b,dz1,dm,db=midpoint_jvp(p.z[i],dz[i],j,r,c,np.array([src[k,i],p.up[0,i]]),np.array([0.,du[0,i]]),p.dt,np.zeros_like(j))
            zz.append(z);dzz.append(dz1);launch.append(b[1]);dlaunch.append(db[1])
        y,m,b,dy,dm,db=midpoint_jvp(p.x,dx,J,R+p.ground,p.C,p.down[0],dd[0],p.dt,d['d_generator'])
        off=p.ne+p.nf
        local=(p.dt*np.diag(R)*m*m)[off:].reshape(p.n,9).sum(axis=1)
        dl=(p.dt*(np.diag(d['d_loss'])*m*m+2*np.diag(R)*m*dm))[off:].reshape(p.n,9).sum(axis=1)
        dq+=p.dt*p.Qe@(d['d_exchange'][:p.ne,off:]@m[off:]+J[:p.ne,off:]@dm[off:]-(p.ground@dm)[:p.ne]+(p.C@(2*dd[0]-p.C.T@dm))[:p.ne])
        npop=p.pop.copy();npool=p.pool.copy();heat=p.heat.copy();yn=y.copy()
        for i in range(p.n):
            sl=slice(off+9*i,off+9*i+9)
            primal,deriv=reaction_jvp(p.pop[i],p.pool[i],T[i],(local[i]+D[k,i])/p.dt,p.dt,p.mat['kinetics'],dn[i],dpool[i],dT[i],(dl[i]+dD[k,i])/p.dt)
            r,a,npool[i]=primal;dr,da,dpool[i]=deriv
            out,der=event_jvp(y[sl],p.pop[i],r,a,p.birth[i],p.vol[i],dy[sl],dn[i],dr,da)
            z1,n1,w=out;dz1,dn1=der
            # Kinetic difference exactly equals birth-removal-mixing on
            # original event; derivative avoids a second independent model.
            heat[i]+=local[i]+D[k,i]-K[k,i]-p.vol[i]*((n1-p.pop[i])@p.chem)-(z1@z1-y[sl]@y[sl])/2
            dh[i]+=dl[i]+dD[k,i]-p.vol[i]*((dn1-dn[i])@p.chem)-(z1@dz1-y[sl]@dy[sl])
            npop[i]=n1;dn[i]=dn1;yn[sl]=z1;dy[sl]=dz1
        if maps[k] is not None:
            primal,deriv=transport_jvp(maps[k],model['simplices'][3],p.vol,npop,npool,heat,yn[off:].reshape(p.n,9),dn,dpool,dh,dy[off:].reshape(p.n,9))
            npop,npool,heat,cur,_=primal;dn,dpool,dh,dcur=deriv
            yn[off:]=cur.ravel();dy[off:]=dcur.ravel()
        dx=dy;dz=dzz;dd=np.vstack((dd[1:],dlaunch));du=np.vstack((du[1:],db))
        receipt=p.step(src[k],D[k],K[k],eta,transport_map=maps[k])
        for a,b0 in zip([yn,*zz,npop,npool,heat],[p.x,*p.z,p.pop,p.pool,p.heat]):
            if np.linalg.norm(a-b0)>1e-8*max(np.linalg.norm(a),np.linalg.norm(b0),1e-30):raise ValueError('primal JVP replay disagreement')
        states.append(p.state());tangents.append(tangent());rows.append(receipt)
    return dict(states=states,tangents=tangents,controller_input_jvp=float(dD.sum()/eta),rows=rows,physical_admission=False)

def fixture():
    from solar_earth_causal_planetary_mesh import fixture_planet
    from solar_earth_planetary_history_inverse import history_replay
    p=fixture_planet(1.);N=3;src=np.zeros((N,len(p.tubes)));src[0,0]=1.
    D=np.ones((N,p.n));K=np.zeros_like(D);dD=np.ones_like(D)*.25
    maps=[np.eye(p.n)]*N
    r=history_jvp(p,src,D,K,dD,lambda T,n,dT,dn:np.zeros_like(n),transport=maps)
    h=1e-4
    plus=history_replay(p,src,D+h*dD,K,transport=maps);minus=history_replay(p,src,D-h*dD,K,transport=maps)
    for a,b,t in zip(plus['states'],minus['states'],r['tangents']):
        err=np.linalg.norm((flat(a)-flat(b))/(2*h)-flat(t))
        assert err<1e-7*max(1.,np.linalg.norm(flat(t)))
    print('PASS fixed-positive-support whole history directional derivative',flush=True)
if __name__=='__main__':fixture()
