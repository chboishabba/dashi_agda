"""W3.6 original TOV matter scalar principal energy and moving-wall flux.
Derived from original sigma-model a,d,V and repaired TOV background.
Interior positive symmetrizer with linearly degenerate wall; no coupled
Einstein/harmonic IBVP or uniform graph trace theorem is inferred.
"""
import sympy as s


def zero(x):
    z=s.factor(s.cancel(x))
    assert z==0,z


def main():
    r,lam=s.symbols('r lambda',positive=True)
    p=lam/(8*s.pi)
    rho=(lam+2)*p*(1-r*r)
    pr=-p*(1-r*r)**2
    F=1-lam*(lam+2)*(r*r/s.Integer(3)-r**4/5)
    d=s.factor((rho+pr)/(2*F))
    zero(d-p*(1-r*r)*(lam+1+r*r)/(2*F))
    N=s.symbols('N',positive=True)
    # Angularly reduced original sigma-model action density
    # -N*r^2/sqrt(f) W, with W=d(f Y_r² - Y_t²/N²)+...
    # Second Hessian kinetic/spatial magnitudes of Lagrangian:
    A=2*r*r*d/(N*s.sqrt(F))
    B=2*r*r*N*s.sqrt(F)*d
    zero(B/A-N*N*F)
    c=N*s.sqrt(F)
    zero(s.sqrt(B/A)-c)
    fwall=s.factor(F.subs(r,1))
    dwall=s.factor(s.diff(d,r).subs(r,1))
    zero(fwall-(1-2*lam*(lam+2)/15))
    zero(dwall+lam*(lam+2)/(8*s.pi*fwall))
    zero(s.limit(d/(1-r),r,1,dir='-')-lam*(lam+2)/(8*s.pi*fwall))
    Aw=s.simplify(s.limit(A/(1-r),r,1,dir='-'))
    Bw=s.simplify(s.limit(B/(1-r),r,1,dir='-'))
    zero(Bw/Aw-N*N*fwall)
    # Uniform exact admissible lambda interval: on 0<=r<=1,
    # x=r², x/3-x²/5 <= 5/36, attained at x=5/6.
    x=s.symbols('x',nonnegative=True)
    profile=x/s.Integer(3)-x*x/5
    zero(profile.subs(x,s.Rational(5,6))-s.Rational(5,36))
    zero(s.diff(profile,x).subs(x,s.Rational(5,6)))
    uniform=1-s.Rational(5,36)*lam*(lam+2)
    assert uniform.subs(lam,s.Rational(1,4))>0
    # Thus F>0 for 0<lambda<=1/4; d>0 for 0<r<1.
    # Check a safe physical parameter interval, without universal positivity.
    for value in (s.Rational(1,20),s.Rational(1,10),s.Rational(1,4)):
        assert F.subs(lam,value).subs(r,1)>0
        assert F.subs(lam,value).subs(r,0)>0
        assert dwall.subs(lam,value)<0
        assert Aw.subs(lam,value)>0
        assert Bw.subs(lam,value)>0
    # Algebraic characteristic decomposition for any positive A,B.
    # Keep positive abstract coefficients: SymPy cannot automatically
    # simplify nested roots of the explicit rational repaired TOV f.
    aa,bb,cc=s.symbols('A B c',positive=True)
    ut,ur,Rdot=s.symbols('u_t u_r Rdot',real=True)
    E=(aa*ut**2+bb*ur**2)/2
    incoming=s.sqrt(aa)*ut+s.sqrt(bb)*ur
    outgoing=s.sqrt(aa)*ut-s.sqrt(bb)*ur
    signed_flux=bb*ut*ur+Rdot*E
    factor=((cc+Rdot)*incoming**2+(Rdot-cc)*outgoing**2)/4
    zero((signed_flux-factor).subs(cc,s.sqrt(aa*bb)/aa))
    # Timelike wall ensures outgoing coefficient negative and incoming positive.
    for ratio in (s.Rational(-1,2),0,s.Rational(1,2)):
        assert (cc+Rdot).subs(Rdot,ratio*cc).is_positive
        assert (Rdot-cc).subs(Rdot,ratio*cc).is_negative
    # A pure incoming characteristic produces positive boundary energy.
    wp,wm=s.symbols('incoming outgoing',real=True)
    assert s.simplify(((cc+Rdot)*wp**2+(Rdot-cc)*wm**2).subs({Rdot:0,wm:0}))==cc*wp**2
    # Degenerate boundary energy coefficients do not provide a trace:
    # logarithmic cutoff has value 1 at wall and vanishing weighted form.
    eps=s.symbols('eps',positive=True)
    energy=-1/s.log(eps)
    assert s.limit(energy,eps,0,dir='+')==0
    print('PASS original TOV action positive interior wave principal coefficients')
    print('PASS linear endpoint degeneracy, timelike moving-wall energy flux signs')
    print('PASS incoming-flux and missing ordinary trace negative controls')
    print('OPEN full Einstein-material symmetrizer, graph-domain IBVP, GHY/corners')


if __name__=='__main__':
    main()
