"""W13.3: full spherical moving trace on the original W13.2 radial path.
Finite trace diagnostic, not a matched spacetime or a physical shell source.
"""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np
import sympy as s

PINS={
    'check_tov_original_radial_history.py':'3ce93aa4a12b17d7f3edf15f3f8c3316f7659a9b',
    'check_tov_repaired_compatible_initial_data.py':'58400eb66a9620b3f9806688a1901d895fe40c57',
}

def pin():
    for name,expected in PINS.items():
        b=Path(__file__).with_name(name).read_bytes()
        actual=hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest()
        if actual!=expected:raise ValueError(('source pin mismatch',name,actual,expected))

def face(R,v,acc,N,f,nt,nu,ft,fr):
    # ds^2=-N^2 dt^2+dr^2/f+r^2 dOmega^2; nt=N_t/N, nu=N_r/N.
    c=N*N-v*v/f
    if min(R,N,f,c)<=0:raise ValueError('non-timelike or invalid moving face')
    gt=nt+2*nu*v-ft*v*v/(2*N*N*f*f)
    gr=f*N*N*nu-ft*v/f-fr*v*v/(2*f)
    # Same outward (increasing areal radius) normal on both faces.
    kt=N/(np.sqrt(f*c)*c)*(acc+gr-v*gt)
    ka=np.sqrt(f+v*v/c)/R
    return dict(clock_sq=float(c),K_tau=float(kt),K_angle=float(ka),
                K_trace=float(kt+2*ka))

def exact():
    N,f,v,a,nt,nu,ft,fr,R=s.symbols('N f v a nt nu ft fr R',real=True)
    g=s.diag(-N*N,1/f);I=g.inv()
    dg=[s.diag(-2*N*N*nt,-ft/f**2),s.diag(-2*N*N*nu,-fr/f**2)]
    G=[[[s.cancel(sum(I[i,k]*(dg[j][k,l]+dg[l][k,j]-dg[k][j,l])/2
        for k in range(2))) for l in range(2)] for j in range(2)] for i in range(2)]
    u=s.Matrix([1,v]);n=s.Matrix([-v,1]);c=N*N-v*v/f
    assert s.cancel((u.T*g*u)[0]+c)==0
    assert (n.T*u)[0]==0
    assert s.cancel((n.T*I*n)[0]-f*c/N**2)==0
    q=s.Matrix([0,a])+s.Matrix([sum(G[i][j][l]*u[j]*u[l]
        for j in range(2) for l in range(2)) for i in range(2)])
    expr=a+f*N*N*nu-ft*v/f-fr*v*v/(2*f)-v*(nt+2*nu*v-ft*v*v/(2*N*N*f*f))
    assert s.cancel((n.T*q)[0]-expr)==0
    assert s.cancel(expr.subs({N:1,f:1,nt:0,nu:0,ft:0,fr:0})-a)==0
    # Static Schwarzschild, and arbitrary accelerated flat wall.
    M=s.Rational(1,10);r=2.;F=1-2*float(M)/r
    out=face(r,0.,0.,np.sqrt(F),F,0.,float(M)/(r*r*F),0.,2*float(M)/r**2)
    assert abs(out['K_tau']-float(M)/(r*r*np.sqrt(F)))<1e-14
    out=face(2.,.3,.2,1.,1.,0.,0.,0.,0.)
    assert abs(out['K_tau']-.2/(1-.3**2)**1.5)<1e-14
    print('PASS exact moving-face normal and connection identities; static and accelerated controls',flush=True)

def run(repaired,n,speed,steps,dt):
    from check_tov_original_radial_history import initial,stage,fields,receiver
    y=np.linspace(0,1,n+1);state=np.array(initial(y,repaired,speed))
    _,d=stage(y,state,repaired);M0=float(d['m'][-1]);rows=[]
    for i in range(steps+1):
        a,d=stage(y,state,repaired);r,J,Z=state
        R=float(r[-1]);v=float(a[0,-1]);m=float(d['m'][-1])
        N=float(d['N'][-1]);f=float(d['f'][-1]);fr=float(d['fr'][-1]);nu=float(d['nu'][-1])
        # Directional derivative of the actual discrete global mass inverse,
        # along the original material-coordinate RHS, not imposed conservation.
        # The pinned fields implementation is analytic on the admitted real branch.
        def mass(S):return fields(y,*S,repaired)[5][-1]
        mdot=float(np.imag(mass(state.astype(complex)+1e-20j*a))/1e-20)
        h=1e-5
        mdot_fd=float((mass(state+h*a)-mass(state-h*a))/(2*h))
        fdot=-2*mdot/R+2*m*v/R**2
        # At the wall the original lapse normalization N=sqrt(f) is exact
        # in the discrete global inverse; Ndot is a material derivative.
        Ndot=fdot/(2*N)
        acc=float(-Ndot*Z[-1]*J[-1]-N*a[2,-1]*J[-1]-N*Z[-1]*a[1,-1])
        ft=fdot-v*fr;nt=Ndot/N-v*nu
        ft_literal=float(d['ft'][-1])
        nt_literal=(ft_literal+v*fr)/(2*f)-v*nu
        inside=face(R,v,acc,N,f,nt,nu,ft,fr)
        literal=face(R,v,acc,N,f,nt_literal,nu,ft_literal,fr)
        F=1-2*M0/R;outside=face(R,v,acc,np.sqrt(F),F,0.,M0/(R*R*F),0.,2*M0/R**2)
        jump={key:outside[key]-inside[key] for key in inside}
        jump_literal={key:outside[key]-literal[key] for key in literal}
        # Conditional Israel inverse ONLY: without exact first-form equality
        # these two traces need not define a single physical surface tensor.
        sigma=-2*jump['K_angle']/(8*np.pi)
        pressure=(jump['K_tau']+jump['K_angle'])/(8*np.pi)
        rec=receiver(M0);rec['inverse_mass']=rec['radial_tidal']*rec['radius']**3/2
        row=dict(t=i*dt,R=R,v=v,acc=acc,mass=m,mass_drift=m-M0,
            mass_dot=mdot,mass_dot_central=mdot_fd,mass_dot_derivative_defect=mdot-mdot_fd,
            f_t_reconstruction=ft,f_t_literal=ft_literal,f_t_defect=ft-ft_literal,
            wall_trace=d['wall_trace'],wall_stress=d['wall_stress'],label_defect=d['label_defect'],
            inside=inside,inside_literal_time_jet=literal,outside=outside,
            jump=jump,jump_literal_time_jet=jump_literal,
            conditional_israel=dict(sigma=float(sigma),pressure=float(pressure),physical_shell=False),
            receiver=rec,material=dict(y=y.tolist(),r=r.tolist(),J=J.tolist(),Z=Z.tolist(),
                m=d['m'].tolist(),N=d['N'].tolist(),rho=d['rho'].tolist(),p=d['p'].tolist()))
        # Fail on invalid numeric data, but do not zero or hide physical defects.
        json.dumps(row,allow_nan=False);rows.append(row)
        print('junction',repaired,speed,i,'/',steps,'clock jump',jump['clock_sq'],
              'K_tau jump',jump['K_tau'],'K_angle jump',jump['K_angle'],'f_t defect',ft-ft_literal,flush=True)
        if i<steps:
            b,_=stage(y,state+dt*a/2,repaired);state+=dt*b
    return dict(repaired=repaired,n=n,speed=speed,dt=dt,history=rows)

def main():
    p=argparse.ArgumentParser();p.add_argument('--exact-only',action='store_true')
    p.add_argument('--n',type=int,default=128);p.add_argument('--steps',type=int,default=2)
    p.add_argument('--dt',type=float,default=1e-4);p.add_argument('--speed',type=float,default=.02)
    p.add_argument('--output',type=Path);a=p.parse_args();exact()
    if a.exact_only:return
    if a.n<32 or not 0<a.dt<.1/a.n or a.steps<1 or a.steps*a.dt>.01:p.error('small comparator only')
    pin();rows=[]
    for repaired in (False,True):
        for speed in (0.,a.speed,-a.speed):
            rows.append(run(repaired,a.n,speed,a.steps,a.dt))
            if a.output:
                tmp=a.output.with_suffix('.tmp')
                tmp.write_text(json.dumps(dict(source_git_blobs=PINS,rows=rows,
                    scope='finite spherical moving trace, mixed reconstruction/literal radial jets; no physical matching or shell acceptance'),allow_nan=False)+'\n')
                tmp.replace(a.output)
    print('COMPLETED finite moving trace diagnostics; inspect signed defects; no physical promotion',flush=True)

if __name__=='__main__':main()
