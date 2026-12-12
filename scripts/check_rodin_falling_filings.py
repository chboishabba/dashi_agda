"""Dimensionless reciprocal single-filing passive trajectory; no apparatus fit."""
import numpy as np
from scipy.integrate import solve_ivp


def run(moment=1., load=.7, copper=.3):
    if min(load,copper)<0 or not np.isfinite([moment,load,copper]).all():
        raise ValueError('passive finite parameters')
    def material(z):
        g=np.exp(-z*z)
        return 1+.2*g,-.4*z*g,-1.4*moment*z*g
    def rhs(t,state):
        z,v,i,wl,wc=state; L,Lz,pz=material(z)
        force=.5*i*i*Lz+i*pz
        return v,1+force,(-(load+copper)*i-(i*Lz+pz)*v)/L,load*i*i,copper*i*i
    def exit_surface(t,state): return state[0]-2
    exit_surface.terminal=True; exit_surface.direction=1
    sol=solve_ivp(rhs,(0,20),[-2,0,0,0,0],events=exit_surface,rtol=1e-10,atol=1e-12,max_step=.02)
    if not sol.success or not len(sol.t_events[0]): raise ValueError('trajectory unresolved')
    z,v,i,wl,wc=sol.y; L=1+.2*np.exp(-z*z)
    residual=.5*v*v+.5*L*i*i+wl+wc-(z+2)
    assert np.max(np.abs(residual))<1e-8
    assert np.min(wl)>=0 and np.min(wc)>=0
    return sol,dict(fall_time=sol.t[-1],peak_abs_current=float(np.max(abs(i))),load_work=wl[-1],copper_work=wc[-1],
                    final_kinetic=.5*v[-1]**2,final_magnetic=.5*L[-1]*i[-1]**2,
                    max_ledger_residual=float(np.max(abs(residual))))


def selftest():
    a,x=run(); b,y=run(-1.); c,z=run(0.); _,w=run(load=0.)
    assert np.allclose(a.t,b.t) and np.allclose(a.y[[0,1,3,4]],b.y[[0,1,3,4]])
    assert np.allclose(a.y[2],-b.y[2])
    assert np.all(c.y[2]==0) and z['load_work']==0
    assert np.isclose(z['fall_time'],np.sqrt(8))
    assert w['load_work']==0 and x['load_work']>0
    assert x['load_work']<=4 and x['fall_time']>z['fall_time']
    print('PASS 14 counted groups (8 per-trajectory ledger/passivity, 6 discriminators)')
    print(x)


if __name__=='__main__': selftest()
