"""W33: actual G3 radial ADM normalization, Kottler junction and G4 source rows.
Conditional circle vacuum and static shell; no calibrated apparatus or full evolution.
"""
import math
import numpy as np
import sympy as s
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

G=6.67430e-11
c=299792458.
g=9.80665


def hopf(e, R=64.):
    # Original u equation, plus integrals scaled by epsilon^2 to avoid cancellation.
    def rhs(r,y):
        u,v,_,_=y;W=16/(3*(1+r*r)**4)
        return v,-e*e*W*u,W*u,r*W*u
    sol=solve_ivp(rhs,(0,R),(0.,1.,0.,0.),rtol=2e-12,atol=2e-14)
    assert sol.success
    u,v,j,i=sol.y[:,-1];Q=8*e*e/9
    n=1-e*e*j;assert abs(v-n)<2e-10
    tailN=Q/(1+R*R)**3
    tailI=16/(15*R**5) # integral r W u <= integral 16/(3 r^6)
    amin=e*e*i/n;amax=e*e*(i+tailI)/(n-tailN)
    # ADM length in 4D Einstein frame: gamma=p^3 delta, m=3a/2.
    tide=208*e*e*n*n/9
    return tide,1.5*amin,1.5*amax


def junction():
    r,m,k,h,h1,h2,eta=s.symbols('r m k h h1 h2 eta',real=True)
    # R=1, interior de Sitter and asymptotically flat Schwarzschild.
    A=1-k*r*r;B=1-2*m/r
    H=s.Function('H')(r);V=(A+B)/2-H*H/4-(A-B)**2/(4*H*H)
    forms=[s.lambdify((m,k,h,h1,h2),s.diff(V,r,j).subs(r,1).subs({H.subs(r,1):h,s.Subs(s.Derivative(H,r),r,1):h1,s.Subs(s.Derivative(H,(r,2)),r,1):h2}),'numpy') for j in range(3)]
    def row(m,k,eta):
        a,b=math.sqrt(1-k),math.sqrt(1-2*m)
        h=a-b;P=m/b+k/a+b-a # 8pi P at R=1
        # h=4pi sigma R; surface conservation at fixed Lambda and mass.
        h1=-h-P;h2=(1+2*eta)*(2*h+P)
        vals=[float(f(m,k,h,h1,h2)) for f in forms]
        assert max(abs(vals[0]),abs(vals[1]))<1e-10
        return h,P,vals[2]
    # A finite local stability witness, not a global material construction.
    rows=[]
    for m in (.01,.05,.1,.2,.3,.4):
        for k in (0.,.001,.01,.05,.1,.2,.3):
            if k>=2*m:continue
            h,p,v=row(m,k,1.)
            if abs(p)<=2*h and v>0:rows.append((m,k,h,p,v))
    assert rows
    print('stable DEC radial shell samples',len(rows),'largest interior k on grid',max(rows,key=lambda x:x[1]),flush=True)
    # Negative exterior mass requires negative sigma for nonnegative interior Lambda.
    for m in (-.001,-.1,-1.):
        for k in (0.,.1,.5):assert math.sqrt(1-k)-math.sqrt(1-2*m)<0
    # Show actual original adverse fixture from donor (different exterior Lambda).
    print('PASS AF shell reverse and radial stability samples; negative M needs negative sigma')


def rmhd():
    q,v2,C,u,rho=s.symbols('q v2 C u rho',real=True)
    p=(q*(1-v2)-C)/2
    density=q-p+u;S=q*v2+3*p+u
    assert s.expand(density+S-(2*q-C+2*u))==0
    assert s.simplify((density+S).subs(q,(2*rho-C-2*u)/(1+v2))-(4*rho-3*C-2*u-2*v2*(2*rho-C-2*u)/(1+v2)))==0
    # Actual BR280 source: parallel velocity and B; q+j²/q=K0+b²,
    # j²=K0 b² psi^-8, K0=1,C=.5. No prescribed independent pump.
    for psi in (1.,1.000001,1.1,2.):
        for b2 in (0.,1.6e-5,.01,.1):
            j2=b2/psi**8;q=(1+b2+math.sqrt((1+b2)**2-4*j2))/2
            vv=j2/q**2;p=(q*(1-vv)-.5)/2
            assert p>0 and vv<1 and q>=1-1e-14
            rho=q-p+b2/2;active=rho+q*vv+3*p+b2/2
            np.testing.assert_allclose(rho,.75+b2,atol=1e-14)
            np.testing.assert_allclose(active-1.5,2*(q-1)+b2,atol=1e-14)
            assert active>=1.5-1e-14
    # Original central source scale: constraint bound psi in [1,1+1/375000].
    e=1/2000;cap=1/375000;bmax=64*e*e
    upper=bmax*(1+2*(1-(1+cap)**-8)/(1-bmax))
    lower=bmax/(1+cap)**8
    for active in (lower,upper):
        L=math.sqrt(active*c*c/(2*g))
        background_focus=.75*c*c/L**2
        background_density=.75*c**4/(8*math.pi*G*L**2)
        print("G4 initial central trace scale m",L,"background Ricci s^-2",background_focus,"background energy density J/m3",background_density)
    # Mean of the exact normal Ricci source, at fixed q or fixed rho,
    # from the same primitive stress map. These are two different ensembles.
    t=np.linspace(0,2*np.pi,4096,endpoint=False);B=.1*np.cos(t);u=B**2/2
    for v in (0.,.1*np.sin(t)):
        v2=v*v;qfixed=np.ones_like(t);qenergy=(1-2*u)/(1+v2)
        fixed=2*qfixed-0.5+2*u;energy=2*qenergy-.5+2*u
        assert np.mean(fixed)>1.5 and np.mean(energy)<1.5
        print('G4 local mean active increment fixed q, fixed rho',np.mean(fixed)-1.5,np.mean(energy)-1.5)
    print('PASS actual BR280 source rows and ensemble-sensitive mean Ricci source, not evolved mean metric')


def run():
    r=s.symbols('r',positive=True)
    assert s.integrate(16*r*r/(3*(1+r*r)**4),(r,0,s.oo))==s.pi/6
    assert s.integrate(16*r/(3*(1+r*r)**4),(r,0,s.oo))==s.Rational(8,9)
    for L in (1.,10.,100.):
        target=g*L*L/c**2;e=brentq(lambda e:hopf(e)[0]-target,0.,.25,xtol=1e-21)
        T,lo,hi=hopf(e);Elo=lo*L*c**4/G;Ehi=hi*L*c**4/G
        leading=9*math.pi/832*c*c*g*L**3/G
        assert abs(T/target-1)<1e-9 and abs(Elo/leading-1)<1e-7 and abs(Ehi/leading-1)<1e-7
        print('G3 length',L,'epsilon',e,'ADM J finite+tail estimate',Elo,Ehi,'leading',leading,flush=True)
    for e in (.025,.1,.25):
        T,lo,hi=hopf(e);assert 0<lo<=hi
        print('G3 finite amplitude',e,'normalized tide',T,'ADM length',lo,hi)
    junction();rmhd();print('PASS W33 cross-family conditional geometry and energy checks')

if __name__=='__main__':run()
