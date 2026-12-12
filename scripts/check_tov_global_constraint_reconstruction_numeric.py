"""W7 finite numerical reconstruction: reuse exact W4 coefficient owner.
Compare global quadratures with independent original mass/lapse ODE.
Both action variants, signed nonstatic data; not time evolution.
"""
import numpy as np
import sympy as s
from scipy.integrate import cumulative_simpson, solve_ivp
from check_tov_repaired_compatible_initial_data import coefficients


def run(repaired,n,k,speed):
    lam=s.Rational(1,10); coeff,_=coefficients(lam,repaired)
    def material(y):
        r=y*(1+k*(1-y*y)); J=1+k*(1-3*y*y)
        Z=speed*y*(1+.3*(1-y*y))
        yy=np.maximum(y,1e-8); rr=yy*(1+k*(1-yy*yy))
        D,H,*_=coeff(yy,rr)
        return r,J,Z,D,H
    y=np.linspace(0,1,n+1);r,J,Z,D,H=material(y)
    assert np.min(J)>0 and np.min(D[:-1])>0
    alpha=8*np.pi*r*D/J
    beta=4*np.pi*r*r*(D/J+J*(D*Z*Z+H))
    integ=lambda a:cumulative_simpson(a,x=y,initial=0.)
    I=integ(alpha);m=np.exp(-I)*integ(np.exp(I)*beta)
    f=1-2*np.divide(m,r,out=np.zeros_like(m),where=r>0)
    assert np.min(f)>0
    qy=8*np.pi*r*J*D*(f/J**2+Z**2)/f
    q=integ(qy);q-=q[-1];N=np.sqrt(f)*np.exp(q)
    def rhs(y,state):
        m,N=state
        if y==0:return (0.,0.)
        r,J,Z,D,H=material(y);f=1-2*m/r
        rho=D*(f/J**2+Z**2)+H;p=D*(f/J**2+Z**2)-H
        return 4*np.pi*r*r*J*rho,N*J*(m+4*np.pi*r**3*p)/(r*r*f)
    sol=solve_ivp(rhs,(0,1),(0.,1.),t_eval=y,rtol=1e-11,atol=1e-13,max_step=1/128)
    assert sol.success
    mref,Nref=sol.y;Nref*=np.sqrt(1-2*mref[-1]/r[-1])/Nref[-1]
    err_m=float(np.max(abs(m-mref)));err_N=float(np.max(abs(N-Nref)))
    assert err_m<1e-7 and err_N<1e-6
    assert abs(N[-1]**2-f[-1])<1e-14
    if k==0 and speed==0:
        exact=float(lam*(lam+2))/2*(y**3/3-y**5/5)
        assert np.max(abs(m-exact))<1e-7
    print('REPAIRED' if repaired else 'BARE',n,k,speed,dict(mass=float(m[-1]),mass_error=err_m,lapse_error=err_N),flush=True)
    return m[-1],err_m,err_N


def main():
    for repaired in (False,True):
        run(repaired,256,0.,0.)
        rows=[run(repaired,n,.005,.02) for n in (128,256,512)]
        assert rows[-1][1]<rows[0][1] and rows[-1][2]<rows[0][2]
        opposite=run(repaired,512,.005,-.02)
        assert abs(opposite[0]-rows[-1][0])<1e-14
    print('PASS global constraint reconstruction, independent ODE, static mass and signed parity')
    print('OPEN compatible nonlinear time iteration, no time evolution performed')

if __name__=='__main__':main()
