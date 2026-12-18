"""W3.8 original TOV material level set: exact moving characteristic boundary ABI.
Source-specific kinematic law with original degenerating d(Y²), NOT full
Einstein harmonic/York characteristic transmission or free-boundary existence.
"""
import sympy as s

def zero(z):
    assert s.simplify(s.factor(z))==0,s.factor(z)

def main():
    N,f,Yr=s.symbols('N f Yr',positive=True)
    Rdot=s.symbols('v',real=True)
    A=s.symbols('A',positive=True)
    c=N*s.sqrt(f)
    ut=-Rdot*Yr
    wp=s.sqrt(A)*ut+s.sqrt(A)*c*Yr
    wm=s.sqrt(A)*ut-s.sqrt(A)*c*Yr
    zero((c+Rdot)*wp+(c-Rdot)*wm)
    refl=s.factor(-(c-Rdot)/(c+Rdot))
    zero(wp-refl*wm)
    # The transported level set has an exact moving-domain energy flux,
    # with no assumption that a zero wall weight bounds unweighted traces.
    B=A*c**2
    moving_flux=B*ut*Yr+Rdot*(A*ut**2+B*Yr**2)/2
    zero(moving_flux+A*Rdot*(c*c-Rdot**2)*Yr**2/2)
    char_flux=((c+Rdot)*wp**2+(Rdot-c)*wm**2)/4
    zero(char_flux-moving_flux)
    zeta=s.symbols('zeta',positive=True)
    zero(s.limit(moving_flux.subs(A,zeta),zeta,0,dir='+'))
    assert s.simplify(moving_flux.subs({A:1,c:2,Rdot:s.Rational(1,2),Yr:1}))<0
    assert s.simplify(moving_flux.subs({A:1,c:2,Rdot:-s.Rational(1,2),Yr:1}))>0
    # Exact material unit-normal gradient and action-sourced conormal.
    D=s.symbols('D',positive=True)
    q=f-Rdot**2/N**2
    nY=(Rdot*ut/N**2+f*Yr)/s.sqrt(q)
    zero(nY-s.sqrt(q)*Yr)
    conormal=-2*D*(Rdot*ut/N**2+f*Yr)
    zero(conormal+2*D*q*Yr)
    # An incoming normal field requires the material surface transport;
    # setting U=0 at nonzero wall speed violates it.
    assert s.factor((c+Rdot)*wp.subs(ut,0)+(c-Rdot)*wm.subs(ut,0))!=0
    # Kinematic boundary relation linearization at finite timelike speed.
    dc,dv,dwp,dwm=s.symbols('dc dv dwp dwm',real=True)
    linear=(c+Rdot)*dwp+(c-Rdot)*dwm+(dc+dv)*wp+(dc-dv)*wm
    driving=s.factor((dc+dv)*wp+(dc-dv)*wm)
    zero(driving-2*s.sqrt(A)*Yr*(c*dv-Rdot*dc))
    dwp_solved=s.solve(s.Eq(linear,0),dwp)[0]
    zero(dwp_solved-(-((c-Rdot)*dwm+2*s.sqrt(A)*Yr*(c*dv-Rdot*dc))/(c+Rdot)))
    # Positivity/finite reflection when coordinate speed is timelike;
    # retain sign of Rdot, no spurious dissipativity claim.
    v=s.symbols('v',real=True)
    for qv in (-s.Rational(1,2),0,s.Rational(1,2)):
        ref=s.simplify(refl.subs(Rdot,qv*c))
        assert ref.is_finite
    # Weight A(z)=z*a1+O(z²): cross forcing proportional to sqrt(z).
    z,a1=s.symbols('z a1',positive=True)
    off=s.factor(s.diff(dwp_solved,dv).subs(A,a1*z))
    zero(off+2*s.sqrt(a1)*s.sqrt(z)*Yr*c/(c+Rdot))
    zero(s.limit(off,z,0,dir='+'))
    # Original coefficient at Y=1; stress and conormal vanish for
    # bounded material gradient, but no ordinary trace is controlled.
    X,lam=s.symbols('X lam',positive=True)
    ff=1-lam*(lam+2)*(X/s.Integer(3)-X*X/5)
    material_d=lam*(1-X)*(lam+1+X)/(16*s.pi*ff)
    zero(material_d.subs(X,1))
    d1=s.factor(s.limit(material_d/(1-X),X,1,dir='-'))
    zero(d1-lam*(lam+2)/(16*s.pi*ff.subs(X,1)))
    print('PASS original material moving-levelset characteristic boundary relation')
    print('PASS exact normal conormal and finite-speed perturbation cross forcing')
    print('PASS sqrt(weight) vanishing gravitational velocity forcing on regular collar')
    print('OPEN full coupled gravitational characteristics, trace and moving GHY')

if __name__=='__main__':main()
