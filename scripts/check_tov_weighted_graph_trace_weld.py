"""W3.6 conditional degenerate graph-domain trace for original TOV wall.
A strengthened graph norm including unweighted L2(u) controls trace when J'=V*u-w*L*u,
J=p*u', p>=a*t, |V|<=b, w<=c*t, unweighted L2(u), and L2(w)(Lu).
The original coefficient p is sourced from the repaired material action;
the unweighted L2 control, V/remainder bounds and coupled PDE remain UNPROVEN.
"""
import sympy as s


def zero(x):
    z=s.factor(s.cancel(x))
    assert z==0,z


def main():
    t,delta,eps=s.symbols('t delta eps',positive=True)
    a,b,c=s.symbols('a b c',positive=True)
    Un,Ln=s.symbols('norm_u norm_Lu',nonnegative=True)
    # J(0)=0 follows only with an existing absolutely continuous J and
    # finite energy norm ∫|J|²/p, since p~t. Otherwise no wall trace.
    assert s.limit(s.integrate(1/t,(t,eps,1)),eps,0,dir='+')==s.oo
    J_bound=b*s.sqrt(t)*Un+s.sqrt(c/s.Integer(2))*t*Ln
    derivative_bound=s.factor(J_bound/(a*t))
    zero(derivative_bound-b*Un/(a*s.sqrt(t))-s.sqrt(c/s.Integer(2))*Ln/a)
    u_shift=s.integrate(derivative_bound,(t,0,delta))
    target=2*b*s.sqrt(delta)*Un/a+s.sqrt(c/s.Integer(2))*delta*Ln/a
    zero(u_shift-target)
    # Pick an x in [delta/2, delta] with |u(x)| <= sqrt(2/delta)||u||_L2.
    # The exact resulting conditional trace constant is explicit.
    bound=s.sqrt(2/delta)*Un+target
    zero(bound-(s.sqrt(2/delta)+2*b*s.sqrt(delta)/a)*Un
               -s.sqrt(c/s.Integer(2))*delta*Ln/a)
    # Original static TOV material coefficient: on the exterior collar
    # s=1-r, the radial energy p(s) ~ p_wall * s.
    r,lam,N=s.symbols('r lam N',positive=True)
    pp=lam/(8*s.pi)
    f=1-lam*(lam+2)*(r*r/s.Integer(3)-r**4/5)
    d=pp*(1-r*r)*(lam+1+r*r)/(2*f)
    B=2*r*r*N*s.sqrt(f)*d
    A=2*r*r*d/(N*s.sqrt(f))
    fp=s.factor(f.subs(r,1))
    wb=s.limit(B/(1-r),r,1,dir='-')
    wa=s.limit(A/(1-r),r,1,dir='-')
    zero(wb-lam*(lam+2)*N/(4*s.pi*s.sqrt(fp)))
    zero(wa-lam*(lam+2)/(4*s.pi*N*fp**s.Rational(3,2)))
    # The form norm alone does not control trace: logarithmic cutoff has
    # unit boundary value and weighted derivative cost -> 0.
    weighted_cost=-1/s.log(eps)
    assert s.limit(weighted_cost,eps,0,dir='+')==0
    # The usual H1 trace proof would divide by a nonzero lower bound p;
    # impossible for the original degenerate material as s->0.
    zero(s.limit(B,r,1,dir='-'))
    for value in (s.Rational(1,20),s.Rational(1,10),s.Rational(1,4)):
        assert (wb.subs({lam:value,N:1})).is_positive
        assert (wa.subs({lam:value,N:1})).is_positive
    print('PASS conditional original material weighted graph trace with explicit constants')
    print('PASS original p,w linear wall asymptotics and no-form-trace negative control')
    print('OPEN actual original V dominance, coupled harmonic boundary graph-domain control')


if __name__=='__main__':
    main()
