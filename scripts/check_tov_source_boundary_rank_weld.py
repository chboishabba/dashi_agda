"""W3.8 same original action: wall vacuum source, Israel and scalar characteristic rank.
The original Y=1 source is traction-free; mass and canonical junction are
independent. This is a partial boundary ABI, not a full harmonic IBVP matrix.
"""
import sympy as s

def zero(z):
    assert s.simplify(s.factor(z))==0,s.factor(z)

def main():
    x,l=s.symbols('x l',positive=True)
    p=l/(8*s.pi);rho=(l+2)*p*(1-x);pr=-p*(1-x)**2
    f=1-l*(l+2)*(x/s.Integer(3)-x*x/5)
    P=(l+2)*(s.Rational(1,3)-x/5)/2-(1-x)**2/2
    pt=pr+x*s.diff(pr,x)+x*l*(rho+pr)*P/(2*f)
    a=s.factor((rho+pt)/2);d=s.factor((rho+pr)/(2*f))
    V=s.factor(rho-2*a-d*f)
    for source in (a,d,V):zero(source.subs(x,1))
    yr,ut,rr,N,F=s.symbols('Yr Ut rr N F',real=True)
    energy=d.subs(x,1)*(F*yr**2+ut**2/N**2)+2*a.subs(x,1)/rr**2+V.subs(x,1)
    pressure=d.subs(x,1)*(F*yr**2+ut**2/N**2)-2*a.subs(x,1)/rr**2-V.subs(x,1)
    current=-2*d.subs(x,1)*s.sqrt(F)*ut*yr/N
    for q in (energy,pressure,current):zero(q)
    # For bounded derivatives the full original source is vacuum at the
    # level set. This does not determine exterior ADM mass.
    R,mi,mo=s.symbols('R mi mo',positive=True)
    v=s.symbols('v',real=True)
    fi=1-2*mi/R;fo=1-2*mo/R
    # In the timelike domain the angular Israel eigenvalue is nonzero
    # unless the enclosed mass is matched.
    inward=s.sqrt(fi+v*v)/R
    outward=s.sqrt(fo+v*v)/R
    zero((inward**2-outward**2)-2*(mo-mi)/R**3)
    assert s.simplify((inward**2-outward**2).subs({mi:s.Rational(1,100),mo:s.Rational(2,100),R:1}))!=0
    # Actual scalar incoming boundary map with material surface velocity.
    c,A=s.symbols('c A',positive=True)
    incoming,outgoing,wall,dspeed=s.symbols('i_s o_s g_wall dv',real=True)
    # Matched gravitational canonical data gm=gp=0 do not constrain
    # scalar waves unless the additional original material condition is used.
    gm,gp=s.symbols('g_metric g_momentum',real=True)
    equations=s.Matrix([gm,gp,(c+v)*incoming+(c-v)*outgoing+2*s.sqrt(A)*yr*c*dspeed])
    coords=s.Matrix([gm,gp,incoming,outgoing,dspeed])
    jac=equations.jacobian(coords)
    assert jac.rank()==3
    assert jac[:2,2:]==s.zeros(2,3)
    solution=s.solve(s.Eq(equations[2],0),incoming)[0]
    zero(solution+((c-v)*outgoing+2*s.sqrt(A)*yr*c*dspeed)/(c+v))
    # Kinematic relation fixes i_s from o_s and dv, but neither o_s
    # nor dv is independently supplied by canonical matching.
    assert s.diff(solution,outgoing)!=0
    assert s.diff(solution,dspeed)!=0
    eps,a1=s.symbols('eps a1',positive=True)
    assert s.simplify(s.limit(s.diff(solution,dspeed).subs(A,eps*a1),eps,0,dir='+'))==0
    # A bounded unweighted scalar derivative produces vanishing weighted
    # material flux at Y=1; cannot infer the unweighted derivative vanishes.
    grad=s.symbols('gradient',real=True)
    zero((d*grad**2).subs(x,1))
    assert grad!=0
    print('PASS original a,d,V all vanish on material level set: rho,p,j vacuum traces')
    print('PASS independent mass/Israel angular jump negative control')
    print('PASS partial gravitational canonical plus actual scalar kinematic boundary rank')
    print('OPEN two-face gravitational evolution modes, velocity dynamics, unweighted graph trace')

if __name__=='__main__':main()
