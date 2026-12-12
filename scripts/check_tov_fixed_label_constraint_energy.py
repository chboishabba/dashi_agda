"""W5 constrained linearized moving-collar energy ingredients.
Exact constraint derivative factors, Hardy/Volterra constants and singular
weighted symmetrizer. Smooth compatible background and collar anchor data
required. Not a global graph or finite-time nonlinear existence result.
"""
import sympy as s


def zero(z):assert s.factor(s.cancel(z))==0,z


def main():
    r,J,N,f=s.symbols('r J N f',positive=True);Z,m=s.symbols('Z m',real=True)
    D,H=s.symbols('D H',real=True) # scaled by 8*pi
    rho=D*(f/J**2+Z**2)+H;p=D*(f/J**2+Z**2)-H
    nu=(m+r**3*p/2)/(r*r*f)
    mr=r*r*J*rho/2;Nr=N*J*nu
    # At the regular wall D=H=0: radial mass and lapse constraint forcing
    # from derivatives of the material state, except the explicit lapse
    # prefactor J multiplying the vacuum geometry, is weighted by D.
    for q in (J,Z):
        zero(s.diff(mr,q).subs({D:0,H:0}))
        zero(s.diff(Nr-N*J*m/(r*r*f),q).subs({D:0,H:0}))
    # The unweighted vacuum lapse term N*J*m/(r²f) must NOT be dropped.
    assert s.diff(Nr,J).subs({D:0,H:0})!=0
    # Use log lapse divided by sqrt(f), not log lapse itself. Its exact
    # radial derivative is J*4pi*r*(rho+p)/f in physical units.
    # Here stress has been multiplied by 8*pi.
    fr=(1-f)/r-r*rho
    qy=s.factor(J*(nu-fr/(2*f)).subs(m,r*(1-f)/2))
    zero(qy-r*J*D*(f/J**2+Z**2)/f)
    for q in (J,Z):zero(s.diff(qy,q).subs(D,0))
    # Thus m and log(N/sqrt(f)) have weighted material forcing.
    # r_y=J remains unweighted. On z in (0,delta), anchor at delta.
    z,delta,eps=s.symbols('z delta eps',positive=True)
    zero(s.integrate(s.log(delta/z),(z,0,delta))-delta)
    zero(s.integrate(z*s.log(delta/z),(z,0,delta))-delta**2/4)
    zero(s.integrate(z,(z,0,delta))-delta**2/2)
    # Weighted L2 of material state controls the volume of its primitive,
    # but cannot control its wall trace. Explicit logarithmic witness.
    mass=s.integrate(1/(z*s.log(1/eps)),(z,eps,1))
    cost=s.integrate(1/(z*s.log(1/eps)**2),(z,eps,1))
    assert s.simplify(mass-1)==0
    assert s.limit(cost,eps,0,dir='+')==0
    # Actual moving-weight derivative is regular in fixed label: D=(1-y²)K.
    y,t=s.symbols('y t',real=True);K=s.Function('K')(y,t);d=(1-y*y)*K
    zero(d.diff(t)/d-K.diff(t)/K)
    # Recheck the weighted energy cancellation after retaining signed flow.
    A=N*s.Matrix([[Z,J],[f/J**3,Z]]);P=s.diag(0,1)
    S=s.Matrix([[f/J**4,Z/J],[Z/J,1]])
    residual=S*A/2-(S*P*A+A.T*P*S)/2
    assert residual.applyfunc(s.factor)==s.zeros(2)
    # Young bound for the remaining bounded lower-order source.
    a,b,k=s.symbols('a b k',real=True)
    zero(k*(a*a+b*b)/2-k*a*b-k*(a-b)**2/2)
    print('PASS weighted constraint forcing in mass and relative lapse, with vacuum lapse term retained')
    print('PASS exact anchored Hardy volume constants and wall-position trace counterexample')
    print('PASS regular fixed-label time weight and leading singular energy cancellation')
    print('OPEN higher graph derivatives, wall trace/clock closure and full nonlinear existence')

if __name__=='__main__':main()
