"""JMD/DASHI: stationary boundary logarithm phase comparator.
Baker's theorem is a classical dependency, not a kernel proof.
Exact algebraic inputs; bounded refinement returns Unknown on exhaustion.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
import sympy as S
from sympy.polys.numberfields import to_number_field
from check_loewner_log_winding import phase_zero

I=S.I
class Unknown(Exception): pass

@lru_cache(None)
def simp(x):
    x=S.sympify(x)
    if x.is_real is True:return S.simplify(x)
    a,b=x.as_real_imag(deep=False)
    return S.simplify(a)+I*S.simplify(b)
@lru_cache(None)
def zero(x):
    x=simp(x)
    if x==0:return True
    if x.is_Rational:return False
    return all(c==0 for c in to_number_field(x).native_coeffs())

@lru_cache(None)
def real_embedding(x):
    x=simp(x)
    p=S.Poly(S.minpoly(x),domain='QQ')
    roots=p.real_roots(radicals=False)
    if p.degree()==1:return p,0,roots[0]
    for j,r in enumerate(roots):
        if p.same_root(r,x):return p,j,r
    raise Unknown('real algebraic embedding not resolved')


@lru_cache(None)
def real_root(x):
    x=simp(x)
    return x if x.is_Rational else real_embedding(x)[2]


@lru_cache(None)
def box(x,bits):
    x=simp(x)
    if x.is_Rational:return Q(x),Q(x)
    p,j,_=real_embedding(x)
    # SymPy may return a scaled CRootOf, not a bare CRootOf. Isolate
    # the actual minimal polynomial in its ordered real embedding.
    intervals=p.intervals(eps=S.Rational(1,1<<bits))
    if len(intervals)!=len(p.real_roots(radicals=False)) or any(m!=1 for _,m in intervals):
        raise Unknown('unexpected minimal polynomial isolation')
    (a,b),_=intervals[j]
    return Q(a),Q(b)

@lru_cache(None)
def sg(x):
    if zero(x):return 0
    for n in (16,32,64,128,256,512):
        l,u=box(x,n)
        if l>0:return 1
        if u<0:return -1
    raise Unknown('algebraic sign precision budget')

def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    v=[x*y for x in a for y in b];return min(v),max(v)
def scale(a,k):return mul(a,(Q(k),Q(k)))
def div(a,b):
    if b[0]<=0<=b[1]:raise Unknown('interval denominator')
    return mul(a,(1/b[1],1/b[0]))
def atan_small(x,n):
    assert abs(x)<=Q(1,2)
    s=sum(((-1)**k*x**(2*k+1)/Q(2*k+1) for k in range(n)),Q(0))
    t=s+(-1)**n*x**(2*n+1)/Q(2*n+1)
    return min(s,t),max(s,t)
@lru_cache(None)
def pi_box(n):return sub(scale(atan_small(Q(1,5),n),16),scale(atan_small(Q(1,239),n),4))
def atan(x,n):
    if x<0:return neg(atan(-x,n))
    if x>1:return sub(scale(pi_box(n),Q(1,2)),atan(1/x,n))
    if x>Q(1,2):return add(scale(pi_box(n),Q(1,4)),atan_small((x-1)/(x+1),n))
    return atan_small(x,n)
@lru_cache(None)
def arg_box(z,n):
    x,y=map(simp,z.as_real_imag()); sx,sy=sg(x),sg(y)
    if sx==0:
        if sy==0:raise Unknown('zero logarithm argument')
        return scale(pi_box(n),Q(sy,2))
    if sy==0:return pi_box(n) if sx<0 else (Q(0),Q(0))
    r=box(simp(y/x),2*n+8);a=(atan(r[0],n)[0],atan(r[1],n)[1])
    return add(a,scale(pi_box(n),sy)) if sx<0 else a

def phase_box(terms,n):
    v=(Q(0),Q(0))
    for c,z in terms:v=add(v,mul(box(c,2*n+8),arg_box(z,n)))
    return v

@lru_cache(None)
def unit(z):
    z=simp(z)
    if zero(z):raise Unknown('zero logarithm argument')
    return simp(z/S.sqrt(simp(z*S.conjugate(z))))

def rational_zero(terms,max_n=128):
    den=lcm(*(int(S.Rational(c).q) for c,z in terms))
    ints=[(int(c*den),z) for c,z in terms if c]
    # A zero argument sum must have positive-real product direction.
    # Retain the fast original multiplicative filter for nonzero forms.
    p=S.prod(unit(z)**k for k,z in ints)
    if not zero(p-1):return False
    # Integer winding is exact even when an interval cannot isolate it.
    # max_n remains in the public signature for existing callers; sg
    # may still refuse on its separate algebraic embedding budget.
    return phase_zero(ints,simp,sg)

def combine(terms):
    out={}
    for c,z in terms:
        z=simp(z);out[z]=simp(out.get(z,0)+c)
    return [(c,z) for z,c in out.items() if not zero(c)]

def exact_zero(terms,max_n=128):
    terms=combine(terms)
    if not terms:return True
    if all(c.is_Rational for c,z in terms):return rational_zero(terms,max_n)
    theta=to_number_field([c for c,z in terms]); d=theta.minpoly.degree()
    rows=[]
    for c,z in terms:
        a=list(map(S.Rational,to_number_field(c,theta).native_coeffs()))
        rows.append([S.S.Zero]*(d-len(a))+a)
    # Baker: algebraic-basis coordinates of a zero logarithm form vanish.
    return all(rational_zero([(a[k],z) for a,(_,z) in zip(rows,terms)],max_n) for k in range(d))

def compare(terms,max_n=128):
    terms=combine(terms)
    if not terms:return 0
    # Fast certified interval signs before expensive algebraic relation test.
    for n in (8,16):
        if n>max_n:break
        a,b=phase_box(terms,n)
        if a>0:return 1
        if b<0:return -1
    if exact_zero(terms,max_n):return 0
    for n in (32,64,128,256):
        if n>max_n:break
        a,b=phase_box(terms,n)
        if a>0:return 1
        if b<0:return -1
    raise Unknown('nonzero phase sign precision budget')

def q(drivers,z):return -sum(b*(p+z)/(p-z) for p,b in drivers)
def chart_factors(drivers,roots):
    # A validated algebraic root list suffices for general algebraic drivers.
    B=sum(b for p,b in drivers);n=len(drivers)
    assert n and len(roots)==n
    assert all(sg(b)>0 and zero(p*S.conjugate(p)-1) for p,b in drivers)
    assert all(not zero(p-r) for j,(p,b) in enumerate(drivers) for r,c in drivers[:j])
    assert all(not zero(p-r) for j,p in enumerate(roots) for r in roots[:j])
    out=[]
    for p in roots:
        assert zero(p*S.conjugate(p)-1) and all(not zero(p-z) for z,b in drivers)
        assert zero(q(drivers,p))
        gamma=simp(B/sum(2*b/((p-z)*S.conjugate(p-z)) for z,b in drivers))
        assert sg(gamma)>0;out.append((p,gamma))
    assert zero(sum(g for p,g in out)-2)
    return out

def phase(factors,z,eta=None):
    # Continuous lift on a ray, including r=0 via supplied eta.
    if zero(z):
        assert eta is not None
        return [(S.S.One,eta)]
    return [(S.S.One,z)]+[(-g,simp(1-z/p)) for p,g in factors]

def difference(a,b,k=0):return a+[(-c,z) for c,z in b]+[(S.Integer(-2*k),-S.S.One)]

def real_poly_roots(p):
    r=p.gen
    # Norm polynomial over QQ may have extraneous roots: filter in the
    # original embedding. For general extensions use the resultant norm.
    if p.domain.is_QQ or p.domain.is_ZZ:
        roots=p.real_roots(radicals=True)
    else:
        K=p.domain;t=S.Dummy('theta');basis=K.mod.to_list()
        def lift_coeff(a):
            v=a.to_list();return sum(S.Rational(x)*t**(len(v)-1-j) for j,x in enumerate(v))
        f=sum(lift_coeff(a)*r**mon[0] for mon,a in p.rep.terms())
        m=sum(S.Rational(a)*t**(len(basis)-1-j) for j,a in enumerate(basis))
        normpoly=S.Poly(S.resultant(m,f,t),r,domain='QQ')
        roots=[u for u in normpoly.real_roots(radicals=True) if zero(p.eval(u))]
    return roots

def boundary_roots(drivers):
    t=S.Symbol("t",real=True)
    u=(1+I*t)/(1-I*t)
    value=S.cancel(q(drivers,u))
    # q is purely imaginary on the circle away from driver poles.
    numerator,denominator=S.cancel(value/I).as_numer_denom()
    p=S.Poly(simp(numerator),t,extension=True)
    roots=[simp((1+I*r)/(1-I*r)) for r in real_poly_roots(p)]
    roots=[r for r in roots if all(not zero(r-z) for z,b in drivers) and zero(q(drivers,r))]
    if all(not zero(-1-z) for z,b in drivers) and zero(q(drivers,-S.S.One)):roots.append(-S.S.One)
    return list(dict.fromkeys(roots))

def critical_radii(drivers,eta,R):
    r=S.Symbol('r',real=True)
    cs=[simp(eta*S.conjugate(z)) for z,b in drivers]
    ds=[1-2*S.re(c)*r+r*r for c in cs]
    num=S.expand(sum(-2*b*S.im(c)*S.prod(ds[j] for j in range(len(ds)) if j!=i)
                     for i,(c,(z,b)) in enumerate(zip(cs,drivers))))
    p=S.Poly(num,r,extension=True)
    if p.is_zero:return None
    roots=real_poly_roots(p)
    # Sympy's real roots are sorted and repeated; deduplicate exactly.
    out=[]
    for u in roots:
        if sg(u)>0 and sg(R-u)>0 and (not out or not zero(u-out[-1])):out.append(u)
    return out

def cross(a,b):return simp(S.im(S.conjugate(a)*b))
def dot(a,b):return simp(S.re(S.conjugate(a)*b))
def same_ray(a,b):return zero(cross(a,b)) and sg(dot(a,b))>0

def fan_order(a,b):
    def half(v):
        s=sg(S.im(v));return 0 if s>0 or (s==0 and sg(S.re(v))>0) else 1
    A,B=half(a),half(b)
    return A-B if A!=B else -sg(cross(a,b))

def visit(drivers,factors,x,rays,max_n=128):
    """Exact visited open sectors, or invariant ray. A sector index is
    the index of its clockwise boundary in the sorted CCW ray list.
    No ordering or synchronization of crossing times is required.
    """
    from functools import cmp_to_key
    if zero(x):return ('origin',(),())
    R=S.sqrt(dot(x,x));assert sg(1-R)>0
    rays=sorted([unit(a) for a in rays],key=cmp_to_key(fan_order))
    rays=[v for j,v in enumerate(rays) if j==0 or not same_ray(v,rays[j-1])]
    assert len(rays)>=2
    if same_ray(rays[0],rays[-1]):rays.pop()
    N=len(rays);target=phase(factors,x);found=set();initial=None
    for j,eta in enumerate(rays):
        if same_ray(x,eta):initial=j;break
    if initial is None:
        found.add(next((j-1)%N for j,v in enumerate(rays) if fan_order(x,v)<0) if fan_order(x,rays[-1])<0 else N-1)
    for j,eta in enumerate(rays):
        roots=critical_radii(drivers,eta,R)
        if roots is None:
            if initial==j:return ('ray',tuple(rays),(j,))
            continue
        radii=[S.S.Zero]+roots+[R]
        endpoints=[phase(factors,simp(r*eta),eta) for r in radii]
        # Each lifted phase is strictly between -2pi and 2pi since
        # sum gamma=2 and all boundary logarithm arguments lie in (-pi/2,pi/2).
        # Hence only periods -1,0,1 can match. Include +/-2 conservatively.
        for k in range(-2,3):
            signs=[compare(difference(a,target,k),max_n) for a in endpoints]
            for u,v in zip(signs,signs[1:]):
                if u*v<0:found.update(((j-1)%N,j))
            for i in range(1,len(signs)-1):
                if signs[i]==0:
                    assert signs[i-1]*signs[i+1]!=0
                    if signs[i-1]*signs[i+1]<0:found.update(((j-1)%N,j))
            if signs[-1]==0:
                assert initial==j and signs[-2]!=0
                found.add((j-1)%N if signs[-2]>0 else j)
    assert found
    return ('sectors',tuple(rays),tuple(sorted(found)))


def main():
    # Scaled RootOf expressions must be enclosed in the original embedding.
    for x in (2*S.sqrt(3)/3,4*S.sqrt(3)/3):
        l,u=box(x,64);assert 0<l<u and u-l<=Q(1,2**64)
        assert S.Rational(l*l)<x*x<S.Rational(u*u)
        assert sg(x)==1 and sg(-x)==-1
    # Period and coefficient-basis tests, not approximate cancellation.
    cases=[([(1,I),(1,I),(-1,-S.S.One)],0), ([(1,-S.S.One),(1,-S.S.One)],1),
           ([(S.sqrt(2),I),(-S.sqrt(2)/2,-S.S.One)],0),
           ([(S.sqrt(2),I),(-S.sqrt(3),I)],-1),
           ([(S.sqrt(2),1+I),(-S.sqrt(2),2+2*I)],0),
           ([(1,-1+I),(-1,1+I)],1), ([(1,-1-I),(-1,1-I)],-1),
           ([(1,2+I),(-1,3+I)],1),
           ([(S.sqrt(2),I),(-S.sqrt(2),I),(S.sqrt(3),-1),(-2*S.sqrt(3),I)],0)]
    for a,b in cases:assert compare(a)==b,(a,b)
    assert rational_zero([(1,I),(1,I),(-1,-S.S.One)],max_n=1)
    assert not rational_zero([(2,-S.S.One)],max_n=1)
    assert rational_zero([(-1,-S.S.One),(1,-S.S.One)],max_n=1)
    # Force actual field-basis reduction (nonzero and zero), not just interval tests.
    assert exact_zero([(S.sqrt(2),I),(-S.sqrt(2)/2,-S.S.One)])
    assert not exact_zero([(S.sqrt(2),I),(-S.sqrt(3),I)])
    # Three non-antipodal positive drivers; roots validated exactly.
    drivers=[(S.S.One,S.S.One),(I,S.S.One),(-I,S.S.One)]
    roots=[-S.S.One,(2+S.sqrt(5)*I)/3,(2-S.sqrt(5)*I)/3]
    f=chart_factors(drivers,roots)
    assert compare(difference(phase(f,S.Rational(1,4)),phase(f,S.Rational(1,2))))==0
    assert compare(difference(phase(f,S.Rational(1,4)+I/8),phase(f,S.Rational(1,4))))==1
    assert compare(difference(phase(f,S.Rational(1,4)-I/8),phase(f,S.Rational(1,4))))==-1
    assert set(boundary_roots(drivers))==set(roots)
    for x,expected in [(S.Rational(1,4),(0,)),(S.Rational(1,4)+I/8,(0,)),(S.Rational(1,4)-I/8,(3,))]:
        assert visit(drivers,f,x,[1,I,-1,-I])[2]==expected
    other=[(S.S.One,S.S.One),(I,S.Integer(2))]
    fo=chart_factors(other,boundary_roots(other))
    assert any(not g.is_Rational for p,g in fo)
    assert visit(other,fo,S.Rational(1,4),[1,I,-1,-I])[2]==(0,)
    # Crossing the positive imaginary boundary before the late sector.
    single=[(-S.S.One,S.S.One)];fs=chart_factors(single,[S.S.One])
    assert visit(single,fs,S.Rational(7,8)+I/8,[1,I,-1,-I])[2]==(0,1)
    omega=(-1+S.sqrt(3)*I)/2
    rays=[1,1+omega,omega,-1,-1-omega,-omega]
    assert visit(drivers,f,S.Rational(1,4)+I/8,rays)[2]==(0,)
    cr=critical_radii(drivers,1+omega,S.Rational(99,100))
    assert len(cr)==1 and isinstance(cr[0],S.CRootOf)
    try:compare([(1,1+I)],max_n=1)
    except Unknown:pass
    else:raise AssertionError('precision refusal missing')
    print('PASS 9 phase signs, 2 Baker-basis tests, 3 chart comparisons, 3 validated root families, 6 exact fan visits, one quartic critical radius and one precision refusal')
if __name__=='__main__':main()
