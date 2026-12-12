"""Signed original-scale Gamma expansion: exact coefficients and numerical controls.
Profile fixture obeys vanishing zeroth and second moments, not selected W.
No interval certificate or kernel acceptance.
"""
from fractions import Fraction as F
import sympy as sp
import mpmath as mp
x,w=sp.symbols('x w')
coeff=[F(-1,4),F(1,48),F(1,32),F(-7,11520),F(-5,1536)]
def exact():
    E=1/(2*x)-sp.exp(-x/2)/(1-sp.exp(-2*x))
    assert all(sp.expand(sp.series(E,x,0,5).removeO()).coeff(x,j)==sp.Rational(c) for j,c in enumerate(coeff))
    rat=-w/(2*(1+w/4))+w*(1-w/4)/(3*(1+w/4)**2)+sp.Rational(2,15)*w*w*(1-sp.Rational(3,2)*w+w*w/16)/(1+w/4)**4
    assert sp.factor(rat+w/8-w*w/64+w/24+sp.Rational(7,960)*w*w)==-w**3*(w+20)*(w*w-24*w+400)/(120*(w+4)**4)
    assert F(64,21)+F(21*400,120*256)+F(1,384)<4
    a,b=sp.symbols('a b')
    p=(1-x*x)**6*(-1+a*x*x+b*x**4)
    sol=sp.solve([sp.integrate(p,(x,-1,1)),sp.integrate(x*x*p,(x,-1,1))],[a,b]); p=sp.expand(p.subs(sol))
    assert sp.integrate(p,(x,-1,1))==sp.integrate(x*x*p,(x,-1,1))==0
    assert p.subs(x,0)==-1
    print('PASS 5 exact kernel coefficients, exact center remainder identity, rational remainder cap, 2 signed fixture moment zeros; fixture:',sol)
    return p

def run():
    p=exact(); mp.mp.dps=55
    pfun=sp.lambdify(x,p,'mpmath'); p0=pfun(mp.mpf(0)); pi=mp.pi
    split=[mp.mpf(j)/8 for j in range(9)]
    G=lambda z:mp.exp(-z/2)/(-mp.expm1(-2*z))
    E=lambda z:1/(2*z)-G(z) if z else -mp.mpf(1)/4
    ep=lambda y:(mp.re(mp.digamma(mp.mpf(1)/4+mp.j*y/2))-mp.log(y/2))/(2*pi)
    co=[mp.mpf(c.numerator)/c.denominator for c in coeff]
    L=mp.quad(lambda u:mp.cos(16*u)*(p0-pfun(u))/u,split)-p0*mp.ci(16)
    T=[2*mp.quad(lambda u:pfun(u)*u**j*mp.cos(16*u),split) for j in range(5)]
    M5=2*mp.quad(lambda u:abs(pfun(u))*u**5,split)
    for r in [8,32,128,1215]:
        r=mp.mpf(r); t=16*r
        # E is nonsingular: avoid catastrophic cancellation at MP quadrature nodes close to 0.
        def safeE(z):
            if abs(z)<mp.mpf('1e-15'):
                return sum(c*z**j for j,c in enumerate(co))
            return E(z)
        exactV=L/r+2*mp.quad(lambda u:pfun(u)*mp.cos(16*u)*safeE(u/r),split)/r**2-2*pi*p0*ep(t)/r
        appr=L/r-T[0]/(4*r**2)+(T[1]/48+p0/6144)/r**3+T[2]/(32*r**4)+(-7*T[3]/11520+7*p0/62914560)/r**5-5*T[4]/(1536*r**6)
        cap=(4*M5+2*pi*abs(p0)/16**6)/r**7
        assert abs(exactV-appr)<cap
        assert abs(ep(t)+1/(48*pi*t*t)+7/(1920*pi*t**4))<1/t**6
        # Direct original digamma physical formula, including independent exponential tail sum.
        if r<=32:
            N=int(65*r); tail=mp.fsum(mp.re(mp.exp((-z+16j))/(z-16j)) for j in range(N) for z in [(2*j+mp.mpf('0.5'))/r])
            # Cancellation-safe integrand near u=0: p0-p(u) factored as u^2 times a polynomial.
            pd=sp.lambdify(x,sp.cancel((sp.Rational(-1)-p)/x**2),'mpmath')
            direct=2*(mp.quad(lambda u:G(u/r)*mp.cos(16*u)*u*u*pd(u),split)+p0*tail)/r**2
            assert abs(direct-exactV)<mp.mpf('1e-40'), (r,direct,exactV)
        print('r',int(r),'variation',mp.nstr(exactV,20),'error',mp.nstr(abs(exactV-appr),8),'cap',mp.nstr(cap,8))
    # Analytic residual mass from theta, not an infinite quadrature certificate.
    for y in [10,100,1000]:
        mass=2*(mp.siegeltheta(y)/pi-y/(2*pi)*(mp.log(y/(2*pi))-1))
        print('truncated residual mass',y,mp.nstr(mass,16))
        assert abs(mass+mp.mpf(1)/4)<mp.mpf(1)/y
    print('PASS 4 high-precision expansion checks, 2 independent direct Gamma-profile integrals, 3 signed mass diagnostics')
if __name__=='__main__':run()
