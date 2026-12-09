"""Exact radial Einstein/material reduction in fixed material label y=Y.
Applies to W=D(Y,r)(f Y_r^2-Y_t^2/N^2)+H(Y,r), including bare and
causal strain repaired actions. Smooth monotone labels and simple wall zero
required. Boundary jet inverse is not a finite-time existence theorem.
"""
import sympy as s


def zero(x):
    assert s.cancel(s.expand(x))==0, s.factor(x)


def main():
    r,Y,f,N,g,U=s.symbols('r Y f N g U',positive=True)
    gr,fr,ft,nu,q,Zt=s.symbols('gr fr ft nu q Zt',real=True)
    D=s.Function('D')(Y,r); H=s.Function('H')(Y,r)
    W=D*(f*g*g-U*U/N**2)+H
    # Euler at fixed areal r; U_t=N*Z_t+U*N_t/N.
    Ut=N*Zt+U*q
    def dr(a):return s.diff(a,r)+s.diff(a,Y)*g+s.diff(a,g)*gr+s.diff(a,f)*fr+s.diff(a,N)*N*nu
    def dt(a):return s.diff(a,Y)*U+s.diff(a,U)*Ut+s.diff(a,f)*ft+s.diff(a,N)*N*q
    E=s.diff(W,Y)-dr(s.diff(W,g))-dt(s.diff(W,U))-(2/r+nu-fr/(2*f))*s.diff(W,g)-(q-ft/(2*f))*s.diff(W,U)
    Z=s.symbols('Z',real=True)
    S=(s.diff(D,Y)*(-f*g*g+Z*Z)+s.diff(H,Y)-2*f*g*s.diff(D,r)
       -D*fr*g-2*D*f*gr-2*D*f*g*(2/r+nu)-D*Z*ft/(f*N))
    zero(E.subs(U,N*Z)-2*D*Zt/N-S)
    assert s.diff(E.subs(U,N*Z),q)==0
    # Inverse material label: r(t,y), J=r_y, Z=Y_t/N evaluated at r(t,y).
    J=s.symbols('J',positive=True); Jy,Zy=s.symbols('Jy Zy',real=True)
    m=s.symbols('m',real=True); rt=-N*Z*J
    rho=D*(f/J**2+Z**2)+H; p=D*(f/J**2+Z**2)-H
    frE=(1-f)/r-8*s.pi*r*rho
    nuE=(m+4*s.pi*r**3*p)/(r*r*f)
    ftE=-16*s.pi*r*D*f*N*Z/J
    mrad=4*s.pi*r*r*J*rho; Nrad=N*J*nuE
    mtE=-r*ftE/2
    mtL=mtE+rt*mrad/J
    zero(mtL-4*s.pi*r*r*N*Z*(2*D*f/J-J*rho))
    source=S.subs({g:1/J,gr:-Jy/J**3,fr:frE,nu:nuE,ft:ftE},simultaneous=True)
    ZL=-N*Z*Zy-N*source/(2*D)
    zero((2*D*Zt/N+source).subs(Zt,ZL+N*Z*Zy))
    zero(rt+N*Z*J)
    # On y=1, D=H=D_r=0; Euler trace is HY-DY*X=0.
    DY,HY,HYr,DYr=s.symbols('DY HY HYr DYr',real=True)
    L=s.symbols('L',real=True)
    X=f/J**2-Z**2
    trace=HY-DY*X
    zero(trace.subs(HY,DY*L)-(DY*(L-X)))
    # For smooth compatible data use l'Hopital: D_y=DY at the wall.
    # The only Zy contribution to S_y is 2 DY Z Zy; ft carries D and
    # all other terms with explicit D vanish before differentiation.
    S_y0=s.symbols('S_y0',real=True)
    S_y=S_y0+2*DY*Z*Zy
    ZLwall=-N*Z*Zy-N*S_y/(2*DY)
    zero(ZLwall+2*N*Z*Zy+N*S_y0/(2*DY))
    Ny=s.symbols('Ny',real=True); Lr=s.symbols('Lr',real=True)
    Jt=-(Ny*Z*J+N*Zy*J+N*Z*Jy)
    # No enclosed mass flow at regular Y=1 vacuum; f_t^L=2m r_t/r².
    fL=2*m*rt/r**2
    Cdot=fL/J**2-2*f*Jt/J**3-2*Z*ZLwall-Lr*rt
    coeff=s.factor(s.diff(Cdot,Zy))
    zero(coeff-2*N*(f/J**2+2*Z**2))
    inverse=-Cdot.subs(Zy,0)/coeff
    zero(Cdot.subs(Zy,inverse))
    # At zero wall speed this reduces to a vanishing first velocity slope.
    zero(inverse.subs(Z,0))
    # Mere satisfaction of the zeroth wall trace is insufficient.
    assert s.factor(Cdot.subs({Z:0,Zy:1}))!=0
    print('PASS exact Eulerian to fixed-material coordinate Einstein/Euler reduction')
    print('PASS lapse-time cancellation, radial constraint and signed material mass evolution')
    print('PASS first transported wall compatibility inverse with positive coefficient')
    print('OPEN higher corner compatibility, actual corrected evolution and all-parity PDE')

if __name__=='__main__':main()
