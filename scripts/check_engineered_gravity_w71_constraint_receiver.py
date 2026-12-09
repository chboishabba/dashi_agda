#!/usr/bin/env python3
"""W71: exact conformal constraint and conditional physical receiver budgets.
No full angular Hessian or physical admission. Classical York/Hardy methods.
"""
from fractions import Fraction as Q
import sympy as s


def main():
    # Fixed canonical covectors and distribution: volume psi^6, p^2 psi^-4.
    x,m,p2=s.symbols('x m p2', positive=True)
    e=s.sqrt(m*m+p2); psi=1+x
    rho_density=psi**-6*s.sqrt(m*m+psi**-4*p2)
    assert s.simplify(s.diff(rho_density,x).subs(x,0)+6*e+2*p2/e)==0
    rho,p,T,V,chi,lap=s.symbols('rho p T V chi lap',real=True)
    # 8*pi*G=1; R=2(rho+T+V). scalar gradient T scales psi^-4.
    dR=-8*lap-8*(rho+T+V)*chi
    drho=-(6*rho+6*p+4*T)*chi
    assert s.expand((dR-2*drho)/8-(-lap+((rho+3*p)/2-V)*chi))==0
    # W66 potential bounds; W62 |rq| <= .0014 and V'' <= .0403.
    Om=Q('1.002'); vmax=Q('.001'); ext=Q('.0403')*Q('.0014')**2/2
    assert ext<vmax
    assert 1-4*Om*vmax>Q('.995')
    assert 1-vmax/6>Q('.9998') # ell=2 angular barrier, physical gradient norm
    # Upper continuity: interior rho<=.012508, p<=rho/3, |U|<=rho+V.
    assert Om*(1+4*Q('.013508'))<Q('1.057')
    # Matter current j bound, physical L^(6/5) <= volume^(1/3) L2.
    # C is total occupation slope, P bound from W66.
    pi=Q(22,7); F=Q('.999'); P=Q('.224'); C=26
    vol=4*pi*Q('1.001')/3
    jp2=4*pi*C*P**5/5
    # Avoid fractional powers by raising the bound to sixth power.
    # Omega^(3/2) maps physical current to W59 Euclidean density.
    assert Om**9*vol**2*jp2**3<Q('.32')**6
    # scalar momentum: |q'| <= .04 r interior; flux bound exterior.
    assert Q('1.001')*Q('.001199')/Q('.999')<Q('.0013')
    grad3=4*pi*Q('1.001')*(Q('.04')**3/6+Q('.0013')**3/3)
    assert Om**9*grad3**2<Q('.06')**6
    # Exact static observer acceleration: a_hat_r=sqrt(F) nu_r,
    # with perturbations delta h_rr=H Y/F and delta nu=u Y.
    F0,H,up,nup,Y=s.symbols('F0 H up nup Y',real=True); F0=s.Symbol('F0',positive=True)
    a=s.sqrt(F0/(1+x*H*Y))*(nup+x*up*Y)
    assert s.simplify(s.diff(a,x).subs(x,0)-s.sqrt(F0)*(up-H*nup/2)*Y)==0
    th=s.symbols('theta',real=True)
    Y2=(3*s.cos(th)**2-1)/2
    assert s.trigsimp(s.diff(Y2,th)+3*s.sin(2*th)/2)==0
    # W52 cutoff surface: delta(log(N*m))=0 at the displaced edge.
    u,beta,qp,Qfield=s.symbols('u beta qp Qfield',real=True)
    zeta=-(u+beta*Qfield)/(nup+beta*qp)
    assert s.cancel(u+nup*zeta-beta*(u*qp-nup*Qfield)/(nup+beta*qp))==0
    # W53 ordinary neutral matter follows Jordan metric exp(-2*q/sqrt(6))*g.
    gamma=s.sqrt(6)/6; Qp=s.symbols('Qp',real=True)
    jordan=s.exp(x*gamma*Qfield*Y)*s.sqrt(F0/(1+x*H*Y))*(nup-gamma*qp+x*(up-gamma*Qp)*Y)
    assert s.simplify(s.diff(jordan,x).subs(x,0)-s.sqrt(F0)*(up-gamma*Qp+(gamma*Qfield-H/2)*(nup-gamma*qp))*Y)==0
    assert s.cancel(u-gamma*Qfield+(nup-gamma*qp)*zeta-(beta+gamma)*(u*qp-nup*Qfield)/(nup+beta*qp))==0
    # W65 common surface mass box, W64 qprime enclosure; p=0 at edge.
    ml,mh=Q('.000073'),Q('.000076'); ql,qh=Q('.001198856221592'),Q('.001198873478480')
    Fmin=1-2*mh; Vs=Q('.0403')*Q('.001')**2/2
    # a=(m+F q'^2/4-V/2)/sqrt(F); sqrt(F)>=F.
    alo=ml+Fmin*ql**2/4-Vs/2
    ahi=(mh+qh**2/4)/Fmin
    assert alo>Q('.000073') and ahi<Q('.000077')
    c=299792458; g=Q('9.80665'); G=Q('6.67430e-11')
    lo=Q('.000073')*c*c/g; hi=Q('.000077')*c*c/g
    print('PASS fixed-covector conformal derivative; Hamiltonian floor .995, ell=2 relative floor .9998')
    print('PASS momentum source dual bounds .32 kinetic + .06 scalar (norm conventions in proof)')
    print('PASS fixed-event observer variation and conservative surface acceleration envelope')
    print('Einstein-frame comparator surface 1g radius bracket (m)',float(lo),float(hi))
    # Jordan circumferential radius R_J=exp(-qe/sqrt(6))*R_E.
    gl,gh=Q('.4082'),Q('.4083'); assert gl**2<Q(1,6)<gh**2
    jl=alo+Fmin*ql*gl; jh=ahi+qh*gh
    assert jl>Q('.000562') and jh<Q('.000567')
    print('Jordan-frame same-compactness surface 1g radius bracket (m)',float(Q('.000562')*c*c/g),float(Q('.000567')*c*c/g))
    print('ordinary 1g monopole mass at 1m (kg)',float(g/G))
    print('OPEN full angular accessible Hessian, source preparation, actual KK scale and physical receiver')


if __name__=='__main__':main()
