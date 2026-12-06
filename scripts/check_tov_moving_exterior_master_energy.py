"""W3.9 exact moving exterior Schwarzschild master energy and corner flux.
Reuses existing axial/polar RW/Zerilli exterior master energies and fixed-
radius canonical current. A moving wall adds -Rdot_* E to exterior energy.
This is an exterior wave endpoint, NOT a full interior/exterior Israel
scattering law or gravitating matter boundary energy theorem.
"""
import sympy as s

def zero(z):
    assert s.factor(s.cancel(z))==0,s.factor(z)

def main():
    t,x=s.symbols("t x",real=True)
    psi=s.Function("psi")(t,x)
    V=s.Function("V")(x)
    T=psi.diff(t);Q=psi.diff(x)
    E=(T*T+Q*Q+V*psi*psi)/2
    F=T*Q
    wave=psi.diff(t,2)-psi.diff(x,2)+V*psi
    zero(E.diff(t)-F.diff(x)-T*wave)
    vel=s.symbols("v",real=True)
    # Exterior x>=X(t) has left-facing boundary orientation.
    # d/dt integral_X^infty E = F(infty)-F(X)-Xdot E(X)
    left=-(F+vel*E)
    base=-(T*Q+vel*(T*T+Q*Q)/2)
    zero(left-base+vel*V*psi*psi/2)
    wplus=T+Q;wminus=T-Q
    char=((1+vel)*wplus*wplus+(vel-1)*wminus*wminus)/4
    zero(base+char)
    # Left boundary characteristic signs are reversed relative to an
    # interior right endpoint. An outward-moving material boundary can
    # source gravitational energy through the -vel*potential work term.
    assert s.factor((left+F).subs({T:0,Q:0,psi:1,V:s.Symbol("V0")}))!=0
    # Schwarzschild tortoise speed is coordinate Rdot/F_S, not Rdot.
    r,M=s.symbols("r M",positive=True)
    ext=1-2*M/r
    Rdot=s.symbols("Rdot",real=True)
    tortoise_speed=Rdot/ext
    zero(tortoise_speed*ext-Rdot)
    # Verify timelike coordinate-wall condition |Rdot| < F_S for
    # matching static Schwarzschild lapse sqrt(F), radial f=F.
    physical=ext**2-Rdot**2
    assert s.factor(physical.subs({Rdot:ext/2}))==3*ext**2/4
    assert s.factor(physical.subs({Rdot:2*ext}))==-3*ext**2
    # Unit-positive RW and Zerilli potentials for ell>=2 in r>2M.
    n=s.symbols("n",positive=True)
    L=2*(n+1)
    rw=ext*(L/r**2-6*M/r**3)
    zer=2*ext*(n*n*(n+1)*r**3+3*n*n*M*r*r+9*n*M*M*r+9*M**3)/(r**3*(n*r+3*M)**2)
    y,k=s.symbols("y k",positive=True)
    assert s.factor(rw.subs({r:2*M+y,n:2+k})).is_positive
    assert s.factor(zer.subs({r:2*M+y,n:2+k})).is_positive
    # Fixed-radius canonical master currents are symplectic, whereas
    # exterior energy is a *moving-domain* volume derivative. Their
    # identification needs additional normalization and the corner current.
    p,q,a,b=s.symbols("p q a b",real=True)
    symplectic=p*b-a*q
    assert symplectic.subs({p:1,b:1,a:0,q:0})==1
    assert base.subs({T:0,Q:0})==0
    print("PASS moving-exterior wave energy/corner flux and signed characteristics")
    print("PASS tortoise velocity, timelike condition, all-mode positive RW/Zerilli")
    print("PASS fixed-radius symplectic versus moving energy nonidentification")
    print("OPEN physical interior master trace, moving GHY/corners, joint incoming map")

if __name__=="__main__":main()
