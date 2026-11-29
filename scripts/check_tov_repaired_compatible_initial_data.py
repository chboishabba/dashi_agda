"""Bare vs repaired radial Einstein initial data with first wall compatibility.
Numerical shooting, not time evolution or a continuum existence proof.
The three solved unknowns are material shape, central lapse and velocity slope.
"""
import argparse
import numpy as np
import sympy as s
from scipy.integrate import solve_ivp, simpson
from scipy.optimize import root


def coefficients(lam, repaired):
    y,r=s.symbols('y r',positive=True); x=y*y; p=lam/(8*s.pi)
    rho=(lam+2)*p*(1-x); pr=-p*(1-x)**2
    F=1-lam*(lam+2)*(x/3-x*x/5)
    P=(lam+2)*(s.Rational(1,3)-x/5)/2-(1-x)**2/2
    pt=pr+y*s.diff(pr,y)/2+x*lam*(rho+pr)*P/(2*F)
    a=(rho+pt)/2; d=(rho+pr)/(2*F); V=rho-2*a-d*F
    c=p*(1-x)/2 if repaired else 0
    b=y*y/(r*r)-1
    D=d+2*c*b/F; H=2*a*y*y/(r*r)+V+c*(b*b-2*b)
    f=s.lambdify((y,r),(D,H,s.diff(D,y),s.diff(D,r),s.diff(H,y)), 'numpy',cse=True)
    wall=[s.diff(D,y),s.diff(D,y,2),s.diff(D,y,r),s.diff(H,y),s.diff(H,y,2),s.diff(H,y,r)]
    wall=[s.factor(q.subs(y,1)) for q in wall]
    w=s.lambdify(r,wall,'numpy',cse=True)
    return f,w


def run(repaired,n,speed):
    lam=s.Rational(1,10); ell=float(lam); f0=1-2*ell*(ell+2)/15
    coeff,wall=coefficients(lam,repaired)
    r0=1e-5
    def field(r,k,h):
        y=r+k*r*(r*r-1)/2; g=1+k*(3*r*r-1)/2; gr=3*k*r
        U=-r*(ell+2)*speed/(ell+1+r*r)+h*r*(r*r-1)/2
        Ur=-(ell+2)*speed*(ell+1-r*r)/(ell+1+r*r)**2+h*(3*r*r-1)/2
        return y,g,gr,U,Ur
    def shoot(k,Nc,h,return_data=False):
        def stress(r,m,N):
            y,g,gr,U,Ur=field(r,k,h); f=1-2*m/r
            if np.any(f<=0) or np.any(N<=0):raise ValueError('nonpositive metric')
            D,H,*_=coeff(y,r); Z=U/N
            return D*(f*g*g+Z*Z)+H,D*(f*g*g+Z*Z)-H
        def rhs(r,x):
            m,N=x; f=1-2*m/r; rho,p=stress(r,m,N)
            return 4*np.pi*r*r*rho,N*(m+4*np.pi*r**3*p)/(r*r*f)
        rho0,_=stress(r0,0,Nc)
        sol=solve_ivp(rhs,(r0,1),(4*np.pi*r0**3*rho0/3,Nc),rtol=2e-10,atol=2e-12,dense_output=True,max_step=1/n)
        assert sol.success
        m,N=sol.y[:,-1]; f=1-2*m; fr=2*m; nu=m/f
        Y,g,gr,U,Ur=field(1,k,h); Z=U/N; Zr=Ur/N-Z*nu
        DY,DYY,DYr,HY,HYY,HYr=wall(1)
        L=HY/DY; Lr=(HYr*DY-HY*DYr)/(DY*DY)
        X=f*g*g-Z*Z; Xr=fr*g*g+2*f*g*gr-2*Z*Zr
        # Analytic r derivative of Euler remainder at the vacuum material wall.
        Sr=-(DYY*g+DYr)*X-DY*Xr+HYY*g+HYr-2*f*g*DYr*g-DY*g*(fr*g+2*f*gr+2*f*g*(2+nu))
        Zte=-N*Sr/(2*DY*g); v=-N*Z/g
        Cdot=v*fr*g*g+2*f*g*(N*(Zr+nu*Z)+v*gr)-2*Z*(Zte+v*Zr)-Lr*v
        residual=np.array([N*N-f,X-L,Cdot])
        if not return_data:return residual
        r=np.linspace(r0,1,n+1); mm,NN=sol.sol(r); rho,p=stress(r,mm,NN)
        masserr=abs(mm[0]+simpson(4*np.pi*r*r*rho,x=r)-m)
        assert np.min(1-2*mm/r)>0 and np.min(NN)>0
        assert abs(rho[-1])+abs(p[-1])<1e-12
        assert masserr<1e-7
        return dict(k=k,Nc=Nc,h=h,mass=m,wall_residual=max(abs(residual)),mass_error=masserr,wall_Zt=Zte+v*Zr,wall_speed=v)
    initial=np.array([speed**2/(2*f0*f0),np.sqrt(f0)*.99,0.])
    before=shoot(*initial)
    solution=root(lambda x:shoot(*x),initial,tol=1e-10)
    assert solution.success,solution.message
    result=shoot(*solution.x,return_data=True)
    assert result['wall_residual']<1e-10
    print('REPAIRED' if repaired else 'BARE',n,speed,result,flush=True)
    return result


def main():
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,nargs='+',default=[120,240,480]);p.add_argument('--speed',type=float,default=.02);cfg=p.parse_args()
    for repaired in (False,True):
        rows=[run(repaired,n,cfg.speed) for n in cfg.n]
        if len(rows)>1:assert abs(rows[0]['h']-rows[-1]['h'])<1e-7
        rev=run(repaired,cfg.n[-1],-cfg.speed)
        assert abs(rev['h']+rows[-1]['h'])<1e-8
        assert abs(rev['mass']-rows[-1]['mass'])<1e-9
    print('PASS separate bare/repaired nonlinear radial constraints and first wall compatibility')
    print('OPEN higher time jets, nonlinear fixed-label evolution, coupled nonspherical domain')

if __name__=='__main__':main()
