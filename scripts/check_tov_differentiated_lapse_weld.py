"""W3.3 exact original-action differentiated Einstein lapse / material Euler weld.

An initial spatial lapse-time logarithmic jet is determined from the original
matter source and the radial Einstein constraint up to one boundary clock
normalization. The apparent lapse-time feedback in material stress cancels
only after imposing the same original scalar Euler equation.

Compatibility identity, NOT time-continuation or GHY existence.
"""
import sympy as s


def zero(x):
    z=s.factor(s.cancel(x))
    assert z==0,z


def main():
    r=s.symbols('r',positive=True)
    Y,Yr,Yrr,U,Ur,Acc,F,Fr,Ft,N,Q,M,Mt=s.symbols(
        'Y Yr Yrr U Ur Acc F Fr Ft N Q M Mt',real=True)
    a,d,V=[s.Function(k) for k in ('a','d','V')]
    A=a(Y**2);D=d(Y**2);Pot=V(Y**2)
    W=D*(F*Yr**2-U**2/N**2)+2*A*Y**2/r**2+Pot
    p=D*(F*Yr**2+U**2/N**2)-2*A*Y**2/r**2-Pot
    rho=W+2*D*U**2/N**2
    zero(p+rho-2*D*(F*Yr**2+U**2/N**2))
    Nr=N*(M+4*s.pi*r**3*p)/(r*r*F)
    S=(s.diff(D,Y)*(-F*Yr**2+U**2/N**2)
       +2*Y**2*s.diff(A,Y)/r**2+4*A*Y/r**2+s.diff(Pot,Y)
       -D*Fr*Yr-2*D*F*Yrr-2*D*F*Yr*(2/r+Nr/N)
       -2*D*U*Q/N**2-D*U*Ft/(F*N**2))
    acceleration=s.factor(-N**2*S/(2*D))
    acceleration0=s.factor(acceleration.subs(Q,0))
    zero(acceleration-acceleration0-U*Q)
    pt=(s.diff(p,Y)*U+s.diff(p,Yr)*Ur+s.diff(p,U)*Acc
       +s.diff(p,F)*Ft+s.diff(p,N)*N*Q)
    pt_euler=s.factor(pt.subs(Acc,acceleration))
    pt0=s.factor(pt.subs({Acc:acceleration0,Q:0}))
    zero(pt_euler-pt0)
    assert s.simplify(s.diff(pt_euler,Q))==0
    nu=(M+4*s.pi*r**3*p)/(r*r*F)
    source=s.factor((Mt+4*s.pi*r**3*pt_euler)/(r*r*F)-nu*Ft/F)
    zero(source-s.factor((Mt+4*s.pi*r**3*pt0)/(r*r*F)-nu*Ft/F))
    flux=-2*D*s.sqrt(F)*U*Yr/N
    ft_einstein=8*s.pi*r*N*s.sqrt(F)*flux
    zero(ft_einstein+16*s.pi*r*D*F*U*Yr)
    mt_einstein=-4*s.pi*r*r*N*s.sqrt(F)*flux
    zero(mt_einstein+r*ft_einstein/2)
    wallf,wallN,wallFr,wallFt,wallNu,wallV=s.symbols(
        'wall_f wall_N wall_Fr wall_Ft wall_nu wall_v',real=True)
    qwall=(wallFt+wallFr*wallV)/(2*wallf)-wallNu*wallV
    Mwall=s.symbols('Mwall',real=True)
    zero(qwall.subs({wallFt:0,wallFr:2*Mwall/r**2,
                     wallNu:Mwall/(r*r*wallf)}))
    assert s.simplify(qwall.subs({wallFt:1,wallFr:0,wallNu:0}))!=0
    zero(pt0.subs({U:0,Ur:0,Ft:0}))
    zero(source.subs({U:0,Ur:0,Ft:0,Mt:0}))
    print('PASS exact original scalar Euler pressure-time source, lapse-time cancellation')
    print('PASS mass flux and differentiated radial Einstein lapse source')
    print('PASS moving Schwarzschild wall clock normalization and counterexample')
    print('OPEN bulk time integration, angular Einstein and physical GHY/corner')


if __name__=='__main__':
    main()
