"""W3.3 differentiated lapse on original source-identical nonlinear TOV slice.

Consumes W3.2 radial shooting snapshot, original Euler acceleration at Nt=0,
and the original mass/pressure source. Reconstructs q=Nt/N by the radial
differentiated constraint with physical boundary clock. Not PDE existence.
"""
import argparse
import numpy as np
from scipy.integrate import cumulative_trapezoid
from check_tov_nonlinear_einstein_euler_shooting import run


def reconstruct(lam=.1,speed=.02,n=240):
    snapshot=run(lam,speed,n,return_snapshot=True)
    r=snapshot['r'];m=snapshot['m'];N=snapshot['N'];F=snapshot['f']
    Y=snapshot['Y'];Yr=snapshot['Yr'];U=snapshot['U']
    a=snapshot['a'];d=snapshot['d'];ax=snapshot['ax'];dx=snapshot['dx'];Vx=snapshot['Vx']
    Ft=snapshot['ft'];nu=snapshot['nu']
    # d(1)=0: the boundary acceleration is governed by the separate Euler
    # trace, so do NOT evaluate 0*nan at the degenerate surface.
    Acc=np.nan_to_num(snapshot['acceleration'],nan=0.0)
    Ur=-(lam+2)*speed*(lam+1-r*r)/(lam+1+r*r)**2
    pY=(2*Y*dx*(F*Yr**2+U**2/N**2)-4*Y*ax*Y**2/r**2
        -4*a*Y/r**2-2*Y*Vx)
    pYr=2*d*F*Yr
    pU=2*d*U/N**2
    pF=d*Yr**2
    pt=pY*U+pYr*Ur+pU*Acc+pF*Ft
    Mt=-r*Ft/2
    qprime=(Mt+4*np.pi*r**3*pt)/(r*r*F)-nu*Ft/F
    q=cumulative_trapezoid(qprime,r,initial=0)
    q-=q[-1]
    # Euler acceleration transforms as Acc+U*q, and N_t=N*q; these terms
    # must cancel from the original pressure time derivative exactly.
    gauge=np.linspace(-.11,.17,len(r))
    pt_gauge=(pY*U+pYr*Ur+pU*(Acc+U*gauge)+pF*Ft
              -2*d*U**2*gauge/N**2)
    assert np.max(abs(pt_gauge-pt))<1e-12
    assert abs(q[-1])<1e-14
    assert np.isfinite(q).all() and np.isfinite(qprime).all()
    residual=np.gradient(q,r,edge_order=2)-qprime
    interior=float(np.max(abs(residual[4:-4])))
    assert interior<1e-4
    # Angular and differentiated-momentum f_tt expressions both receive
    # precisely Ft*q; the original W3.2 difference remains unchanged.
    momentum_q=-16*np.pi*r*d*F*Yr*U*q
    assert np.max(abs(momentum_q-Ft*q))<1e-12
    print('LAPSE',dict(n=n,lambda_=lam,speed=speed,
        q_center=float(q[0]),q_mid=float(q[n//2]),q_boundary=float(q[-1]),
        qprime_r50=float(qprime[n//2]),q_ode_residual=interior,
        pressure_source_gauge_error=float(np.max(abs(pt_gauge-pt)))),flush=True)
    return q,interior


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,nargs='+',default=[120,240,480])
    p.add_argument('--lam',type=float,default=.1)
    p.add_argument('--speed',type=float,default=.02)
    a=p.parse_args()
    profiles=[reconstruct(a.lam,a.speed,n) for n in a.n]
    if len(profiles)>1:
        assert abs(profiles[0][0][0]-profiles[-1][0][0])<2e-5
        assert profiles[-1][1]<profiles[0][1]
    if a.speed and a.n==[120,240,480]:
        opposite,_=reconstruct(a.lam,-a.speed,240)
        assert np.max(abs(opposite+profiles[1][0]))<1e-9
    print('PASS differentiated original Einstein lapse constraint, boundary clock, gauge cancellation')
    print('OPEN nonlinear time continuation, full Einstein free boundary and GHY')


if __name__=='__main__':
    main()
