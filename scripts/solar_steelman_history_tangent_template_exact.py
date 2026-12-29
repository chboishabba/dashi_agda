"""Exact symbolic local Jacobian templates of the original occupied 48-cell
store-ratio, material force, signed directed flight, rotor, anchor and
reservoir laws. Reuse one identity per cell/face; this is NOT yet the
whole 599D RHS-to-assembly theorem or a physical constitutive admission.
"""
import sympy as S

def same(x,y):return S.factor(S.cancel(x-y))==0

def cell_ratio_force():
    e0,e1,h0,h1=S.symbols('e0 e1 h0 h1',real=True)
    z,z0,F0,F1,S0,S1=S.symbols('z z0 F0 F1 S0 S1',real=True,nonzero=True)
    phase=h1-h0;store=S0+S1*phase;f=F0+F1*phase
    ratio=(e0+e1)/store;force=ratio*f
    occupied={e0:S0/2,e1:S0/2,h0:0,h1:0,z:z0}
    for v,expected in zip((e0,e1,h0,h1),(1/S0,1/S0,S1/S0,-S1/S0)):
        assert same(S.diff(ratio,v).subs(occupied),expected)
    for v,expected in zip((e0,e1,h1,h0),
       (F0/S0,F0/S0,F1-F0*S1/S0,-F1+F0*S1/S0)):
        assert same(S.diff(force,v).subs(occupied),expected)
    power=-z*force
    assert same(S.diff(power,z).subs(occupied),-F0)
    assert same(S.diff(power,h1).subs(occupied),-z0*(F1-F0*S1/S0))
    return True

def equal_half_stores():
    e0,e1,dot,S0,S1=S.symbols('e0 e1 dot S0 S1',real=True,nonzero=True)
    a=dot*e0/(e0+e1);b=dot*e1/(e0+e1)
    occupied={e0:S0/2,e1:S0/2,dot:S1}
    for v,expected in ((e0,S1/(2*S0)),(e1,-S1/(2*S0))):
        assert same(S.diff(a,v).subs(occupied),expected)
        assert same(S.diff(b,v).subs(occupied),-expected)
    assert same(S.diff(a,dot).subs(occupied),S.Rational(1,2))
    assert same(S.diff(b,dot).subs(occupied),S.Rational(1,2))
    return True

def occupied_signed_face():
    F,g=S.symbols('F gain',positive=True)
    x,y,xpast,ypast,yolder=S.symbols('x y xpast ypast yolder',real=True)
    old=F*x*y+g*(x-y)
    launch=F*x*ypast+g*(x-ypast)
    arrive=F*xpast*yolder+g*(xpast-yolder)
    source=-old+(old-launch)
    dest=old+(-old+arrive)
    eq={x:1,y:1,xpast:1,ypast:1,yolder:1}
    assert same(source,-launch) and same(dest,arrive)
    for v,expected in ((x,-(F+g)),(ypast,-(F-g)),(y,0),(xpast,0)):
        assert same(S.diff(source,v).subs(eq),expected)
    for v,expected in ((xpast,F+g),(yolder,F-g),(x,0),(y,0)):
        assert same(S.diff(dest,v).subs(eq),expected)
    assert same(source.subs(eq),-F) and same(dest.subs(eq),F)
    # For negative original flow exchange src/dst before using this law.
    return True

def rotor_anchor():
    thk,thl,p0,p1,phi,mom=S.symbols('thk thl p0 p1 phi mom',real=True)
    g=S.Rational(1,2)
    t=S.sin(thl-thk)+g*(p1-p0)
    assert same(S.diff(t,thl).subs({thl:0,thk:0}),1)
    assert same(S.diff(t,thk).subs({thl:0,thk:0}),-1)
    assert same(S.diff(t,p1),g)
    anchor=S.sin(2*thk-phi)+g*(2*p0-mom)
    for v,expected in ((thk,2),(phi,-1),(p0,1),(mom,-g)):
        assert same(S.diff(anchor,v).subs({thk:0,phi:0}),expected)
    return True

def reservoir():
    phi,W,i,d,dp,Wstar=S.symbols('phi W i d dp Wstar',real=True,positive=True)
    source=(d+dp*phi)*S.sqrt(W/Wstar)
    nominal={phi:0,W:Wstar,i:d}
    # Original old source 2*s0 and correction 2*(s-s0) combine to 2*s.
    current_source=2*source
    reservoir_source=-2*i*source+i*i
    assert same(S.diff(current_source,phi).subs(nominal),2*dp)
    assert same(S.diff(current_source,W).subs(nominal),d/Wstar)
    assert same(S.diff(reservoir_source,phi).subs(nominal),-2*d*dp)
    assert same(S.diff(reservoir_source,W).subs(nominal),-d*d/Wstar)
    assert same(S.diff(reservoir_source,i).subs(nominal),0)
    return True

def fixture():
    assert cell_ratio_force() and equal_half_stores()
    assert occupied_signed_face() and rotor_anchor() and reservoir()
    print('PASS exact 48-cell/47-face reusable ratio/force/split/flight/rotor/reservoir templates')
if __name__=='__main__':fixture()
