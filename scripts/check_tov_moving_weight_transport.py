"""W3.6 moving-weight energy identity and material wall transport.
Original d(Y²) has a simple zero at Y=1. With a regular nonzero
material-label gradient and a level set transported by the wall, its
moving-coordinate logarithmic derivative is bounded at the wall.
This conditional local weight fact is not a full hyperbolic IBVP estimate.
"""
import sympy as s


def zero(q):
    assert s.factor(s.cancel(q))==0,s.factor(q)


def main():
    t,r=s.symbols('t r',real=True)
    A=s.Function('A')(t,r);B=s.Function('B')(t,r)
    u=s.Function('u')(t,r);force=s.Function('force')(t,r)
    E=(A*u.diff(t)**2+B*u.diff(r)**2)/2
    flux=B*u.diff(t)*u.diff(r)
    PDE=(A*u.diff(t)).diff(t)-(B*u.diff(r)).diff(r)-force
    source=force*u.diff(t)-A.diff(t)*u.diff(t)**2/2+B.diff(t)*u.diff(r)**2/2
    zero(E.diff(t)-flux.diff(r)-PDE*u.diff(t)-source)
    speed=s.symbols('Rdot',real=True)
    # Use strictly positive abstract coefficients for characteristic algebra;
    # the full variable-coefficient PDE identity was checked above.
    ap,bp,ut,ur=s.symbols('ap bp ut ur',positive=True)
    flux_moving=bp*ut*ur+speed*(ap*ut**2+bp*ur**2)/2
    w_in=s.sqrt(ap)*ut+s.sqrt(bp)*ur
    w_out=s.sqrt(ap)*ut-s.sqrt(bp)*ur
    cs=s.symbols('c',positive=True)
    abstract=s.expand(((cs+speed)*w_in**2+(speed-cs)*w_out**2)/4)
    zero((abstract-flux_moving).subs(cs,s.sqrt(bp/ap)))
    # Original repaired material d(X)=(1-X)*K(X), K(1)>0 for
    # 0<lambda<=1/4. Only its exact original action source is used.
    lam,z,g,h,gt,ht=s.symbols('lam z g h gt ht',positive=True)
    X=s.symbols('X',real=True)
    fp=1-lam*(lam+2)*(X/s.Integer(3)-X**2/5)
    D=lam/(8*s.pi)*(1-X)*(lam+1+X)/(2*fp)
    Z=1-g*z+h*z*z
    Y=Z**2
    d=D.subs(X,Y)
    # t-derivative at fixed wall-distance z=R(t)-r:
    # g_t=gt, h_t=ht, and the moving-frame derivative is D_t=∂t+Rdot∂r.
    dt_d=s.diff(d,g)*gt+s.diff(d,h)*ht
    ratio=s.factor(s.limit(dt_d/d,z,0,dir='+'))
    zero(ratio-gt/g)
    slope=s.factor(s.limit(d/z,z,0,dir='+'))
    fwall=fp.subs(X,1)
    zero(slope-lam*(lam+2)*g/(8*s.pi*fwall))
    assert s.factor(s.diff(d,z).subs(z,0)-slope)==0
    # If wall transport fails (Y_t+Rdot Y_r !=0 at boundary), the
    # untransported derivative d_t/d has a 1/z singularity. Show the
    # failure independently by adding a nonzero shift to the label rate.
    extra=s.symbols('extra',real=True,nonzero=True)
    faulty=s.factor(dt_d+s.diff(D,X).subs(X,Y)*2*Z*extra)
    divergent=s.limit(z*faulty/d,z,0,dir='+')
    zero(divergent+extra/g)
    assert s.factor(divergent)!=0
    # Relative time-weight growth can be bounded if g_t/g and the
    # metric/lapse background derivative ratios have finite bounds.
    print('PASS variable-coefficient principal energy divergence and moving flux')
    print('PASS exact original wall material-weight transport log derivative')
    print('PASS untransported moving-wall singular log-weight negative control')
    print('OPEN metric time-jet bounds, real incoming field, graph trace, coupled IBVP')


if __name__=='__main__':
    main()
