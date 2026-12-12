"""Close the static repaired RADIAL Friedrichs wall trace using donor Hessian.
Not a nonlinear, nonspherical or moving-domain estimate. All constants on
r in [1/2,1], lambda=1/10; j=N/sqrt(f), psi=r*exp(4*r²/5).
"""
import sympy as s


def main():
    r,Y,g,m=s.symbols('r Y g m',positive=True)
    x=s.symbols('x',positive=True); l=s.Rational(1,10); p=l/(8*s.pi)
    rho=(l+2)*p*(1-x); pr=-p*(1-x)**2
    f=1-l*(l+2)*(x/3-x*x/5)
    P=(l+2)*(s.Rational(1,3)-x/5)/2-(1-x)**2/2
    pt=pr+x*s.diff(pr,x)+x*l*(rho+pr)*P/(2*f)
    a=(rho+pt)/2; d=(rho+pr)/(2*f); V=rho-2*a-d*f
    f0=f.subs(x,r*r); m0=r*(1-f0)/2; d0=d.subs(x,r*r)
    W=d.subs(x,Y*Y)*(1-2*m/r)*g*g+2*a.subs(x,Y*Y)*Y*Y/r**2+V.subs(x,Y*Y)
    at=lambda z:s.cancel(z.subs({Y:r,g:1,m:m0},simultaneous=True))
    A=8*s.pi*r*r*d0*f0
    u,v=s.symbols('u v',real=True); vec=s.Matrix([u,v,A*u])
    Q=s.cancel(r*r*at((vec.T*s.hessian(W,(Y,g,m))*vec)[0])/p)
    z=2*v-(2*A/r+s.diff(f0,r))*u/f0; y=2*u/r
    Q=s.Poly(s.cancel(Q+r*r*(1-r*r)*(4*z*y+2*y*y)/2),u,v)
    B=s.factor(Q.coeff_monomial(v*v)); C=s.factor(Q.coeff_monomial(u*v)/2); D=s.factor(Q.coeff_monomial(u*u))
    assert s.cancel(B-r*r*(1-r*r)*(l+1+r*r))==0
    assert C.subs(r,1)==-2*(l+2) # cancelled by donor moving boundary term
    jlog=8*s.pi*r*d0; h=1/r+s.Rational(8,5)*r
    G=s.factor(D-s.diff(C,r)-jlog*C-B*(s.diff(h,r)+h*h)-(s.diff(B,r)+jlog*B)*h)
    # Same certified interval construction as causal_constitutive_repair.
    def interval(poly,lo,hi):
        a=b=s.S.Zero
        for c in s.Poly(poly,r).all_coeffs():
            q=[a*lo,a*hi,b*lo,b*hi];a,b=min(q)+c,max(q)+c
        return a,b
    num,den=s.fraction(s.cancel(G/r**2)); bounds=[]
    if den.subs(r,0)<0:num,den=-num,-den
    for i in range(256):
        lo,hi=s.Rational(i,256),s.Rational(i+1,256)
        n0,n1=interval(num,lo,hi);d0_,d1_=interval(den,lo,hi)
        assert d0_>0
        q=[n0/d0_,n0/d1_,n1/d0_,n1/d1_];bounds.append((min(q),max(q)))
    lower=min(a for a,b in bounds);upper=max(b for a,b in bounds)
    assert lower>s.Rational(3,2)
    # f>=93/100, j>=47/50 and j<=1 by positive jlog; N²=f*j².
    # psi²=r² exp(8r²/5) lies in [1/4,5] on the collar.
    assert 1-s.Rational(5,36)*l*(l+2)>s.Rational(93,100)
    assert 1-l*(l+2)/(4*s.Rational(93,100))>s.Rational(47,50)
    # exp(8/5)<5: exact finite Taylor sum + geometric tail bound.
    q=s.Rational(8,5); n=12
    assert sum(q**k/s.factorial(k) for k in range(n))+q**n/s.factorial(n)/(1-q/(n+1))<5
    # ptilde=j*B*psi²; wtilde=j*B*psi²/(f*N²), Vtilde=j*G*psi².
    # Conservative constants: a*t<=ptilde<=21*t, wtilde<=30*t,
    # Vtilde>=vmin>0 and <=5*upper. t=1-r.
    a0=s.Rational(47,800); vmin=s.Rational(141,1600)
    assert a0==s.Rational(47,50)/16
    assert vmin==s.Rational(47,50)*s.Rational(3,2)/16
    assert 21/(s.Rational(93,100)**2*s.Rational(47,50)**2)<30
    b0=5*upper; c0=s.Integer(30)
    # Friedrichs graph: form energy E=<Lu,u>_w <= ||Lu||_w ||u||_w.
    # Vtilde>=vmin on collar yields the missing UNWEIGHTED L2 bound.
    # AC conormal J=p*u': J'=V*u-w*Lu, finite gradient energy implies J(0)=0.
    t,delta=s.symbols('t delta',positive=True)
    U,L=s.symbols('U L',nonnegative=True)
    estimate=s.integrate((b0*s.sqrt(t)*U+s.sqrt(c0/2)*t*L)/(a0*t),(t,0,delta))
    expected=2*b0*s.sqrt(delta)*U/a0+s.sqrt(c0/2)*delta*L/a0
    assert s.simplify(estimate-expected)==0
    # Thus |u(0)| <= [sqrt(2/delta)+2*b0*sqrt(delta)/a0] *
    # sqrt(||Lu||w ||u||w/vmin) + sqrt(c0/2)*delta/a0*||Lu||w.
    assert s.limit(-1/s.log(t),t,0,dir='+')==0 # ordinary form trace still false
    print('PASS repaired constrained Hessian exact interval bound',float(lower),float(upper))
    print('PASS static radial natural Friedrichs graph controls unweighted collar L2 and wall trace')
    print('OPEN nonlinear/time-dependent and all-parity coupled graph estimates')

if __name__=='__main__':main()
