"""W3.9 moving worldtube correction to existing axial/polar master
canonical current versus exterior RW/Zerilli energy.

The earlier fixed-radius canonical coefficient identity holds, but the
worldtube derivative transports master pair p,q. The advective correction
kappa*Xdot*(p*q)_x and moving exterior energy term -Xdot*E are distinct.
No assumption that unprovided GHY/corner and master reconstruction pay them.
"""
import sympy as s

def zero(x):
    assert s.simplify(s.factor(x)) == 0,s.factor(x)

def main():
    t,x=s.symbols('t x',real=True)
    p=s.Function('p')(t,x)
    q=s.Function('q')(t,x)
    mass,n,r=s.symbols('M n r',positive=True)
    F=1-2*mass/r
    L=2*(n+1)
    # Reuse exact positive harmonic-normalized canonical strengths:
    kodd=L*(L-2)/(64*s.pi)   # odd CPM with L=ell(ell+1)
    keven=n*(n+1)/(16*s.pi) # polar Moncrief coeff
    assert kodd.is_positive and keven.is_positive
    kappa=s.symbols('kappa',positive=True)
    omega=-kappa*(p*q.diff(t)-p.diff(t)*q)
    local_correction=kappa*(p*q).diff(t)
    zero(omega+local_correction-2*kappa*p.diff(t)*q)
    speed=s.symbols('Rdot',real=True)
    world_speed=s.factor(speed/F)
    zero(world_speed*F-speed)
    transported=kappa*((p*q).diff(t)+world_speed*(p*q).diff(x))
    corner_extra=kappa*world_speed*(p*q).diff(x)
    zero(omega+transported-2*kappa*p.diff(t)*q-corner_extra)
    assert s.simplify(corner_extra.subs({speed:0}))==0
    assert s.simplify(corner_extra.subs({speed:F/2,
        p:s.exp(t+x),q:s.exp(2*x-t)}))!=0
    # Exterior right-half-line moving energy. The potential term is
    # essential, including positive axial and polar Schwarzschild modes.
    V=s.Function('V')(x)
    T=p.diff(t);Q=p.diff(x)
    energy=(T*T+Q*Q+V*p*p)/2
    flux=T*Q
    boundary_work=-(flux+world_speed*energy)
    char=((1+world_speed)*(T+Q)**2+
          (world_speed-1)*(T-Q)**2)/4
    zero(boundary_work+char+world_speed*V*p*p/2)
    # The canonical transport contribution is NOT by itself the missing
    # wave-energy boundary work; variable field data separate them.
    mismatch=s.factor(corner_extra-boundary_work)
    fixture={mass:s.Rational(1,100),r:1,speed:s.Rational(1,10),
             p:s.exp(t+x),q:s.exp(2*x-t),V:s.Function('V0')(x)}
    assert s.simplify(mismatch.subs(fixture).subs({t:0,x:0,
            s.Function('V0')(0):1}))!=0
    # Independent positive exterior RW/Zerilli potential and timelike wall.
    RW=F*(L/r**2-6*mass/r**3)
    Zer=2*F*(n*n*(n+1)*r**3+3*n*n*mass*r*r+9*n*mass*mass*r+9*mass**3)/(r**3*(n*r+3*mass)**2)
    y,k=s.symbols('y k',positive=True)
    assert s.factor(RW.subs({r:2*mass+y,n:2+k})).is_positive
    assert s.factor(Zer.subs({r:2*mass+y,n:2+k})).is_positive
    assert s.simplify((F*F-speed*speed).subs(speed,F/2))==3*F*F/4
    assert s.simplify((F*F-speed*speed).subs(speed,2*F))==-3*F*F
    print('PASS fixed-radius canonical vs moving-worldtube advective correction')
    print('PASS tortoise moving exterior master energy, potential and signed modes')
    print('PASS distinct corner/current and exterior-energy work negative controls')
    print('OPEN physical interior master trace, moving GHY and true coupled energy')

if __name__=='__main__':main()
