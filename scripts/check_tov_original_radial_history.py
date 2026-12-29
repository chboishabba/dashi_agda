"""Coarse original bare/repaired radial finite comparator, not a PDE proof.
No artificial wall projection; retain finite constraint/compatibility defects.
"""
import argparse
import json
import hashlib
from pathlib import Path
import numpy as np
import sympy as s
from scipy.integrate import cumulative_simpson, solve_ivp
from functools import lru_cache

@lru_cache(None)
def source(repaired):
    from check_tov_repaired_compatible_initial_data import coefficients
    raw=Path(__file__).with_name("check_tov_repaired_compatible_initial_data.py").read_bytes()
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+bytes([0])+raw).hexdigest()=="58400eb66a9620b3f9806688a1901d895fe40c57"
    return coefficients(s.Rational(1,10),repaired)


def fields(y,r,J,Z,repaired):
    coeff,wall=source(repaired)
    yy=y.copy();rr=r.copy();yy[0]=1e-7;rr[0]=yy[0]*J[0]
    D,H,Dy,Dr,Hy=coeff(yy,rr)
    assert np.min(J)>0 and np.min(D[:-1])>0
    alpha=8*np.pi*r*D/J
    beta=4*np.pi*r*r*(D/J+J*(D*Z*Z+H))
    integ=lambda a:cumulative_simpson(a,x=y,initial=0.)
    I=integ(alpha);m=np.exp(-I)*integ(np.exp(I)*beta)
    f=1-2*np.divide(m,r,out=np.zeros_like(r),where=r>0)
    assert np.min(f)>0
    rho=D*(f/J**2+Z**2)+H;p=D*(f/J**2+Z**2)-H
    q=integ(8*np.pi*r*J*D*(f/J**2+Z**2)/f);N=np.sqrt(f)*np.exp(q-q[-1])
    fr=np.divide(1-f,r,out=np.zeros_like(r),where=r>0)-8*np.pi*r*rho
    nu=np.divide(m+4*np.pi*r**3*p,r*r*f,out=np.zeros_like(r),where=r>0)
    ft=-16*np.pi*r*D*f*N*Z/J
    return D,H,Dy,Dr,Hy,m,f,N,rho,p,fr,nu,ft


def initial(y,repaired,speed):
    if speed==0:return y.copy(),np.ones_like(y),np.zeros_like(y)
    from check_tov_repaired_compatible_initial_data import run
    data=run(repaired,120,speed);k,h,Nc=(data[n] for n in ('k','h','Nc'))
    r=y.copy()
    for _ in range(8):r-=(r+k*r*(r*r-1)/2-y)/(1+k*(3*r*r-1)/2)
    J=1/(1+k*(3*r*r-1)/2)
    def U(r):return -r*2.1*speed/(1.1+r*r)+h*r*(r*r-1)/2
    coeff,_=source(repaired)
    def rhs(r,state):
        m,N=state
        if r==0:return [0.,0.]
        Y=r+k*r*(r*r-1)/2;g=1+k*(3*r*r-1)/2;f=1-2*m/r
        D,H,*_=coeff(Y,r);rho=D*(f*g*g+(U(r)/N)**2)+H;p=rho-2*H
        return [4*np.pi*r*r*rho,N*(m+4*np.pi*r**3*p)/(r*r*f)]
    sol=solve_ivp(rhs,(0,1),(0.,Nc),t_eval=r,rtol=1e-11,atol=1e-13,max_step=1/128)
    assert sol.success
    return r,J,U(r)/sol.y[1]


def stage(y,state,repaired):
    r,J,Z=state;D,H,Dy,Dr,Hy,m,f,N,rho,p,fr,nu,ft=fields(y,r,J,Z,repaired)
    grad=lambda a:np.gradient(a,y,edge_order=2)
    Jy,Zy=grad(J),grad(Z);rt=-N*Z*J;jt=grad(rt)
    X=f/J**2-Z**2
    S=np.zeros_like(y);i=slice(1,-1)
    S[i]=(-Dy*X+Hy-2*f*Dr/J-D*fr/J+2*D*f*Jy/J**3-2*D*f/J*(2/np.where(r>0,r,1)+nu)-D*Z*ft/(f*N))[i]
    zt=np.zeros_like(y);zt[i]=(-N*Z*Zy)[i]-N[i]*S[i]/(2*D[i])
    # Actual simple-zero wall l'Hopital, conditional on zero trace.
    DY,DYY,DYr,HY,HYY,HYr=source(repaired)[1](r[-1]);j=-1
    Xy=fr[j]/J[j]-2*f[j]*Jy[j]/J[j]**3-2*Z[j]*Zy[j]
    Sy=(-(DYY+DYr*J[j])*X[j]-DY*Xy+HYY+HYr*J[j]-2*f[j]*DYr/J[j]
        -DY*fr[j]/J[j]+2*DY*f[j]*Jy[j]/J[j]**3-2*DY*f[j]/J[j]*(2/r[j]+nu[j]))
    zt[j]=-N[j]*Z[j]*Zy[j]-N[j]*Sy/(2*DY)
    return np.array([rt,jt,zt]),dict(m=m,f=f,N=N,rho=rho,p=p,fr=fr,nu=nu,ft=ft,wall_trace=float(X[-1]-HY/DY),wall_stress=float(abs(rho[-1])+abs(p[-1])),label_defect=float(np.max(abs(grad(r)-J))))


def receiver(M,R=2.):
    f=1-2*M/R
    if f<=0:raise ValueError('receiver not static timelike')
    return dict(mass=float(M),radius=R,lapse=float(np.sqrt(f)),radial_tidal=float(2*M/R**3),held_acceleration=float(M/(R**2*np.sqrt(f))),kretschmann=float(48*M*M/R**6))


def run(repaired,n,speed,steps,dt):
    y=np.linspace(0,1,n+1);state=np.array(initial(y,repaired,speed));a,d=stage(y,state,repaired);M=float(d['m'][-1]);out=[]
    for k in range(steps+1):
        a,d=stage(y,state,repaired);r,J,Z=state;R=r[-1];fext=1-2*M/R;f=d['f'][-1];N=d['N'][-1];v=a[0,-1]
        c=N*N-v*v/f;ce=fext-v*v/fext
        assert min(c,ce,fext)>0 and R<2
        rec=receiver(M);rec['inverse_mass']=rec['radial_tidal']*rec['radius']**3/2
        out.append(dict(t=k*dt,wall_radius=float(R),wall_speed=float(v),mass_drift=float(d['m'][-1]-M),wall_trace=d['wall_trace'],wall_stress=d['wall_stress'],label_defect=d['label_defect'],induced_clock_sq_defect=float(c-ce),angular_K_defect=float((np.sqrt(f+v*v/c)-np.sqrt(fext+v*v/ce))/R),receiver=rec,material=dict(y=y.tolist(),r=r.tolist(),J=J.tolist(),Z=Z.tolist(),m=d["m"].tolist(),N=d["N"].tolist(),rho=d["rho"].tolist(),p=d["p"].tolist())))
        if k<steps:
            b,_=stage(y,state+dt*a/2,repaired);state+=dt*b
        print('radial clock',k,'/',steps,'mass drift',out[-1]['mass_drift'],'wall trace',out[-1]['wall_trace'],flush=True)
    assert max(abs(z['mass_drift']) for z in out)<1e-7 and max(abs(z['wall_trace']) for z in out)<1e-5
    assert np.isfinite(state).all() and np.max(abs(state[0:1]))<2
    return dict(repaired=repaired,n=n,speed=speed,dt=dt,history=out,scope='finite midpoint comparator; no wall projection, no exact nonlinear matching or continuum acceptance')


def main():
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=128);p.add_argument('--steps',type=int,default=2);p.add_argument('--dt',type=float,default=1e-4);p.add_argument('--speed',type=float,default=.02);p.add_argument('--output');a=p.parse_args()
    if a.n<32 or not 0<a.dt<.1/a.n or a.steps<1 or a.steps*a.dt>.01:p.error('small comparator only')
    rows=[run(repaired,a.n,speed,a.steps,a.dt) for repaired in (False,True) for speed in (0.,a.speed,-a.speed)]
    for i in (0,3):
        assert abs(rows[i+1]['history'][0]['receiver']['mass']-rows[i+2]['history'][0]['receiver']['mass'])<1e-10
        assert abs(rows[i+1]['history'][0]['wall_speed']+rows[i+2]['history'][0]['wall_speed'])<1e-10
        assert abs(rows[i]['history'][0]['receiver']['mass']-.014)<1e-7
    if a.output:
        with open(a.output,'w') as f:json.dump(rows,f,indent=2,allow_nan=False)
    print('PASS six finite source-to-exterior comparator paths; residuals retained, not certified',flush=True)

if __name__=='__main__':main()
