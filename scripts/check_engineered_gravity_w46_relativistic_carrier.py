#!/usr/bin/env python3
"""W46: relativistic reduced-mode identities, not continuum equilibrium."""
import sympy as S
q,x=S.symbols('q x',real=True)
N,a,P,U=S.symbols('N a P U',positive=True)
m=S.Function('m')(q); Z=S.Function('Z')(q)
y=P-a*x; e=S.sqrt(m*m+y*y)
V=N*e+Z*x*x/2+U/Z
assert S.simplify(S.diff(V,x)-(Z*x-N*a*y/e))==0
assert S.simplify(S.diff(V,x,2)-(Z+N*a*a*m*m/e**3))==0
assert S.simplify(S.diff(V,q,x)-(S.diff(Z,q)*x+N*a*y*m*S.diff(m,q)/e**3))==0
assert S.simplify(S.diff(e,q,2)-((S.diff(m,q)**2+m*S.diff(m,q,2))/e-(m*S.diff(m,q))**2/e**3))==0
f,w=S.symbols('f w',positive=True)
M,K=S.symbols('M K',positive=True)
b=(S.exp(S.sqrt(S.Rational(2,3))*q)-1+f)/f
mass=S.exp(-q/S.sqrt(6))*S.sqrt(M*M+K*K/b**2)
slope=1/S.sqrt(6)+S.sqrt(S.Rational(2,3))*w/f
curve=2*w*(1-f+2*(1-w))/(3*f*f)
at=lambda expr:S.simplify(expr.subs(q,0).subs(K,S.sqrt(w/(1-w))*M))
# avoid radicals in simplification by directly replacing K^2/(M^2+K^2).
assert S.simplify(S.diff(S.log(mass),q).subs(q,0)+slope.subs(w,K*K/(M*M+K*K)))==0
assert S.simplify(S.diff(S.log(mass),q,2).subs(q,0)-curve.subs(w,K*K/(M*M+K*K)))==0
lam=S.sqrt(6)/f
assert S.simplify(slope/lam-f/6-w/3)==0
# At field equilibrium Z=1, x=N a v, energy per carrier e0.
v,s,t,r,E,X=S.symbols('v s t r E X',positive=True)
# frozen minus Schur loss, rewrite as manifestly nonnegative sum.
H=X*X*lam*lam+E*(1-v*v)*(t+s*s*(1+v*v))-X*X*(lam-s*(1-v*v))**2/(1+r)
Hpos=X*X*(lam*lam*r+s*(1-v*v)*(2*lam-s*(1-v*v)))/(1+r)+E*(1-v*v)*(t+s*s*(1+v*v))
assert S.simplify(H-Hpos)==0
# Inertial penalty r=N a^2 (1-v^2)/e0, and x=N a v.
E0=S.symbols('E0',positive=True)
assert S.simplify((N*a*v)**2-N*E0*(N*a*a*(1-v*v)/E0)*v*v/(1-v*v))==0
# Exact scalar tadpole at balanced reference is -E(1-v²)s.
# This derivative is strictly negative for massive carriers, regardless of charge sign.
for ff in [S.Rational(1),S.Rational(1,10),S.Rational(1,100)]:
    for ww in [S.Rational(0),S.Rational(1,2),S.Rational(1)]:
        ss=slope.subs({f:ff,w:ww}); tt=curve.subs({f:ff,w:ww}); ll=lam.subs(f,ff)
        assert 0<ss/ll<=S.Rational(1,2) and tt>=0
        for vv in [S.Rational(1,10),S.Rational(1,2),S.Rational(9,10)]:
            for rr in [S.Rational(1,10),S.Integer(1),S.Integer(10)]:
                e_total=S.Integer(1); x2=rr*vv*vv/(1-vv*vv)
                hh=H.subs({X:S.sqrt(x2),E:e_total,s:ss,t:tt,v:vv,r:rr,f:ff})
                assert float(hh)>0
print('PASS: exact relativistic Hessian, KK mass log derivatives, positive reduced curvature, 81 rational-parameter fixtures')
# For V0'=0, imbalance required for a stationary reference: UE=UB-E*d*s/lambda.
# k=0 here isolates source Hessian, not a claim about physical vacuum.
for ff,ww,v2,rr,positive in [(S.Rational(1),S.Rational(1,2),S.Rational(1,4),S.Rational(2),True),(S.Rational(1),S.Rational(1,100),S.Rational(99,100),S.Rational(1,10000),False)]:
    ss=slope.subs({f:ff,w:ww}); tt=curve.subs({f:ff,w:ww}); ll=lam.subs(f,ff); d=1-v2
    x2=rr*v2/d; ue=S.simplify(x2/2-d*ss/ll)
    assert ue>0
    logz2=-2*(1-ff)/ff**2
    reduced=S.simplify((H.subs({X:S.sqrt(x2),E:1,s:ss,t:tt,v:S.sqrt(v2),r:rr,f:ff})-d*ss*(ll-logz2/ll))/ll**2)
    assert (reduced>0)==positive
    print('stationary source example: UE/E=',ue,'H/(lambda^2 E)=',reduced)
print('PASS: stationary imbalance positive and negative curvature controls')
