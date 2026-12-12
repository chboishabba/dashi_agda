"""JMD/DASHI: classical Hopf relative fibre, section and winding controls.
Exact rational and algebraic arithmetic. Uses existing lifted-product owner.
Independent executable model, not an Agda/Lean acceptance receipt.
"""
from fractions import Fraction as Q
from itertools import product
import sympy as S
from check_loewner_log_winding import multiply, power


def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(x,s):return tuple(a*s for a in x)
def bar(x):return (x[0],-x[1],-x[2],-x[3])
def norm(x):return sum(a*a for a in x)
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e


ONE=(Q(1),Q(0),Q(0),Q(0));ZERO=scale(ONE,0);K=(Q(0),Q(0),Q(0),Q(1))
def axis(x):return mul(mul(x,K),bar(x))
def hopf(a,b):return scale(mul(a,bar(b)),2),norm(a)-norm(b)
def relative(a,b,c,d):return add(mul(bar(a),c),mul(bar(b),d))
def sphere(v):
    s=norm(v);return ((1-s)/(1+s),)+tuple(2*a/(1+s) for a in v)


def main():
    # Exhaustive pair comparison on a finite rational SU(2) sample.
    units=sorted(set(sphere(v) for v in product((Q(-1),Q(0),Q(1)),repeat=3))|{scale(ONE,-1)})
    axis_equal=0
    for g,h in product(units,repeat=2):
        r=mul(bar(g),h);assert norm(r)==1
        same=axis(g)==axis(h)
        assert norm(add(axis(g),scale(axis(h),-1)))==4*(r[1]**2+r[2]**2)
        assert same==(r[1]==r[2]==0)
        if same:
            assert mul(g,r)==h;axis_equal+=1
    # Include both poles and general S7 points. Verify all known orbit witnesses.
    pairs=[(ONE,ZERO),(ZERO,ONE)]
    for j in range(24):
        v=tuple(Q((j*13+i*7)%19-9,11) for i in range(7));p=sphere(v)
        pairs.append((p[:4],p[4:]))
    for a,b in pairs:
        assert norm(a)+norm(b)==1
        for u in units:
            c,d=mul(a,u),mul(b,u)
            assert hopf(a,b)==hopf(c,d)
            r=relative(a,b,c,d)
            assert r==u and norm(r)==1 and mul(a,r)==c and mul(b,r)==d
    # Independent non-orbit controls using all pair comparisons.
    for (a,b),(c,d) in product(pairs,repeat=2):
        u=relative(a,b,c,d)
        assert (hopf(a,b)==hopf(c,d))==(norm(u)==1 and mul(a,u)==c and mul(b,u)==d)
        x,s=hopf(a,b);y,t=hopf(c,d)
        assert norm(add(c,scale(mul(a,u),-1)))+norm(add(d,scale(mul(b,u),-1)))==1-norm(u)
        assert norm(add(x,scale(y,-1)))+(s-t)**2==4*(1-norm(u))
    # Algebraic north/south spinor charts: actual transition on C*.
    def simp(z):return S.simplify(S.expand_complex(z))
    def sign(z):
        if z.is_zero:return 0
        if z.is_positive:return 1
        if z.is_negative:return -1
        raise ValueError('fixture sign unknown')
    phases=(S.S.One,S.I,-S.S.One,-S.I)
    count=0
    for u in phases:
        for r in (S.Rational(1,3),S.S.One,S.Integer(3)):
            z=r*u;D=S.sqrt(1+r*r)
            north=(1/D,z/D);south=(1/z/S.sqrt(1+1/r**2),1/S.sqrt(1+1/r**2))
            tau=S.conjugate(u)
            assert all(simp(a*tau-b)==0 for a,b in zip(north,south))
            count+=1
    # Actual transition cocycle lifted on a sequence of selected frame phases.
    for a,b,c in product(phases,repeat=3):
        def transition(x,y):return multiply(power(x,-1,simp,sign),(y,0),simp,sign)
        assert multiply(transition(a,b),transition(b,c),simp,sign)==transition(a,c)
    # Ordered overlap loop, explicitly quarter-turn lifts, not endpoints alone.
    # North->south clutching tau=conjugate(z/|z|) winds -1.
    path=phases+(phases[0],);lift=(S.S.One,0)
    for a,b in zip(path,path[1:]):
        delta=simp(S.conjugate(b)/S.conjugate(a))
        lift=multiply(lift,(delta,0),simp,sign)
    assert lift==(S.S.One,-1)
    # Connection and curvature in the north stereographic chart.
    x,y,r=S.symbols('x y r',real=True);D=1+x*x+y*y
    Ax=-y/D;Ay=x/D
    F=S.simplify(S.diff(Ay,x)-S.diff(Ax,y))
    assert S.simplify(F-2/D**2)==0
    # A_S=A_N-d arg z; independently differentiate in reciprocal chart.
    X=x/(x*x+y*y);Y=-y/(x*x+y*y);Den=1+X*X+Y*Y
    sx=(-Y*S.diff(X,x)+X*S.diff(Y,x))/Den
    sy=(-Y*S.diff(X,y)+X*S.diff(Y,y))/Den
    assert S.simplify(sx-Ax-y/(x*x+y*y))==0
    assert S.simplify(sy-Ay+x/(x*x+y*y))==0
    assert S.integrate(2*r/(1+r*r)**2,(r,0,S.oo))==1
    print(f'PASS {len(units)**2} axis comparisons ({axis_equal} equal); {len(pairs)*len(units)} quaternionic relative witnesses; {len(pairs)**2} pair/metric controls; {count} local section transitions; 64 lifted cocycles; winding -1 and curvature flux 2pi')


if __name__=='__main__':main()
