"""JMD/DASHI: exact stationary one/antipodal driver quotient.
Classical Loewner/Koenigs and Prony identities retain attribution.
Inputs: rational Eisenstein coordinates, positive rational weights.
No numerical event-time comparisons in the decision.
"""
from itertools import product
import sympy as S
Q=S.Rational
Z=(Q(0),Q(0)); ONE=(Q(1),Q(0)); W=(Q(0),Q(1))

def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(x,r):return tuple(a*r for a in x)
def mul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c-b*d

def conj(x):return x[0]-x[1],-x[1]
def norm(x):return x[0]**2-x[0]*x[1]+x[1]**2
def div(x,y):return scale(mul(x,conj(y)),1/norm(y))
def cross(x,y):return mul(conj(x),y)[1]
def power(x,n):
    p=ONE
    for _ in range(n):p=mul(p,x)
    return p

def chart(x,axis,c):
    v=mul(x,conj(axis))
    return div(x,add(add(ONE,scale(v,c)),mul(v,v)))

def reflect(x,axis):return scale(mul(mul(axis,axis),conj(x)),1/norm(axis))
def axes_for(axis,c):
    return (axis,mul(axis,(Q(1),Q(2)))) if c==0 else (axis,)
def coarse(x):
    a,b=x; return max(a,b)-max(b,0),max(a,b)-max(a,0)
def sector(x,eta):
    a,b=mul(x,conj(eta));return a>=0 and a>=b

def ray_polynomials(x,axis,c,eta):
    # h(r eta) conj(h(x))/r has denominator |D|² > 0.
    r=S.Symbol('r',real=True); v=scale(mul(eta,conj(axis)),r)
    D=add(add(ONE,scale(v,c)),mul(v,v))
    num=mul(mul(eta,conj(chart(x,axis,c))),conj(D))
    return tuple(S.Poly(S.expand(p),r,domain='QQ') for p in num)

def sign(v):
    v=S.simplify(v);s=S.sign(v)
    assert s in (-1,0,1),(v,s)
    return int(s)

def before_sign(p,r):
    # sign strictly below the given root.
    for j in range(p.degree()+1):
        s=sign(p.eval(r))
        if s:return s*(-1)**j
        p=p.diff()
    return 0

def safe_sector(x,axis,c,eta):
    if not sector(x,eta):return False
    if x==Z:return True
    # Closed sector; upper CCW and lower CW exits are forbidden.
    for boundary,forbidden in ((mul(eta,(Q(1),Q(1))),-1),
                               (mul(eta,(Q(0),Q(-1))),1)):
        A,P=ray_polynomials(x,axis,c,boundary)
        R2=norm(x)/norm(boundary)
        if P.is_zero:
            # Constant-phase boundary ray is invariant. If x is on it,
            # it stays on it; otherwise it cannot be encountered.
            continue
        for r,k in P.real_roots(multiple=False):
            if sign(r)<=0 or sign(A.eval(r))<=0:continue
            order=sign(r*r-R2)
            if order<0 and k%2:return False
            if order==0 and before_sign(P,r)==forbidden:return False
    return True

def invisible(x,axis,c):
    return x==Z or (coarse(x)==Z and any(cross(a,x)==0 for a in axes_for(axis,c)))

def equivalent(x,y,axis,c):
    assert norm(axis)==1 and abs(c)<=2
    assert norm(x)<1 and norm(y)<1
    if x==y:return True
    if invisible(x,axis,c) and invisible(y,axis,c):return True
    # A nonaxis pair needs a positive observation ray on a symmetry line.
    for a in axes_for(axis,c):
        if y!=reflect(x,a):continue
        for eta in (ONE,W,power(W,2)):
            if cross(a,eta)==0 and safe_sector(x,axis,c,eta) and safe_sector(y,axis,c,eta):
                return True
    return False

def numerical_path(x,axis,c):
    # Independent diagnostic only; inverse branch near zero is chosen by
    # rationalized quadratic formula. Does not enter exact acceptance.
    import cmath
    om=complex(-.5,3**.5/2)
    C=lambda v:float(v[0])+float(v[1])*om
    a=C(axis); w=C(chart(x,axis,c))/a
    out=[]
    for j in range(401):
        r=10**(-j/100); u=r*w
        v=2*u/(1-float(c)*u+cmath.sqrt((1-float(c)*u)**2-4*u*u))
        p=a*v; b=2*p.imag/3**.5; aa=p.real+b/2
        out.append(coarse((aa,b)))
    return out

def main():
    # Verify the original rational chart for actual one/opposite sources.
    z,c=S.symbols('z c'); h=z/(1+c*z+z*z)
    assert S.cancel(z*S.diff(h,z)/h-(1-z*z)/(1+c*z+z*z))==0
    # Inverse recurrence g=w(1+c*g+g²): first four coefficients.
    w=S.symbols('w');g=w+c*w*w+(c*c+1)*w**3+(c**3+3*c)*w**4
    assert S.series(g-w*(1+c*g+g*g),w,0,5).removeO().expand()==0
    # Exact guard controls and whole-history decisions on reflected pairs.
    states=[(Q(a,8),Q(b,8)) for a,b in product(range(-6,7,3),repeat=2)
            if norm((Q(a,8),Q(b,8)))<1]
    axes=[ONE,W,(Q(8,7),Q(3,7))]
    n=0;eq=0;ref=0;checked=0;miss=0
    for axis,cc in product(axes,(Q(2),Q(-2),Q(1),Q(-1),Q(2,3))):
        for x in states:
            y=reflect(x,axis); assert norm(y)==norm(x)
            decision=equivalent(x,y,axis,cc)
            assert decision==equivalent(y,x,axis,cc)
            n+=1;eq+=decision;ref+=not decision
            # Sparse independent numeric cross-check, no claim of completeness.
            if n%11==0:
                p=numerical_path(x,axis,cc);q=numerical_path(y,axis,cc)
                diff=max(max(abs(a-b) for a,b in zip(u,v)) for u,v in zip(p,q))
                if decision:assert diff<1e-8,(x,axis,cc,diff)
                elif diff<1e-8:miss+=1
                checked+=1
    for axis in axes:
        for a,x in product(axes_for(axis,Q(0)),states):
            y=reflect(x,a)
            decision=equivalent(x,y,axis,Q(0))
            assert decision==equivalent(y,x,axis,Q(0))
            n+=1;eq+=decision;ref+=not decision
            if n%11==0:
                p=numerical_path(x,axis,Q(0));q=numerical_path(y,axis,Q(0))
                diff=max(max(abs(a-b) for a,b in zip(u,v)) for u,v in zip(p,q))
                if decision:assert diff<1e-8,(x,axis,diff)
                elif diff<1e-8:miss+=1
                checked+=1
    assert equivalent((Q(1,4),Q(1,8)),conj((Q(1,4),Q(1,8))),ONE,Q(1))
    assert not equivalent((Q(3,4),Q(1,4)),conj((Q(3,4),Q(1,4))),ONE,Q(-2))
    assert equivalent((Q(-1,4),Q(0)),(Q(-1,2),Q(0)),ONE,Q(1))
    assert not equivalent((Q(1,4),Q(1,8)),reflect((Q(1,4),Q(1,8)),axes[2]),axes[2],Q(1))
    print('PASS',n,'exact reflected-pair decisions;',eq,'equal;',ref,'distinct')
    print('PASS',checked,'independent numerical diagnostic paths;',miss,'exact refusals unresolved by finite numerical sampling')
if __name__=='__main__':main()
