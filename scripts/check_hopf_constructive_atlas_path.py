"""JMD/DASHI local positive-root atlas and robust witnessed path lift.
Rational interval arithmetic and original lifted-product composition.
Cauchy box, path error, lower norm and Lipschitz promises are source obligations.
"""
from fractions import Fraction as Q
from math import isqrt,ceil
import sympy as S
from check_loewner_log_winding import multiply


def point(x):return Q(x),Q(x)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def mul(a,b):
    v=[x*y for x in a for y in b];return min(v),max(v)
def div(a,b):
    if b[0]<=0:raise ValueError('positive denominator not admitted')
    return mul(a,(1/b[1],1/b[0]))
def square(a):
    return (Q(0) if a[0]<=0<=a[1] else min(a[0]**2,a[1]**2),max(a[0]**2,a[1]**2))
def sqrt_box(a,bits):
    if a[0]<0 or a[1]<a[0] or bits<0:raise ValueError('sqrt admission')
    d=1<<bits
    fl=lambda t:isqrt(t.numerator*d*d//t.denominator)
    return Q(fl(a[0]),d),Q(fl(a[1])+1,d)
def cmul(a,b):return add(mul(a[0],b[0]),neg(mul(a[1],b[1]))),add(mul(a[0],b[1]),mul(a[1],b[0]))
def conj(a):return a[0],neg(a[1])
def norm(a):return add(square(a[0]),square(a[1]))
def contains(a,x):return a[0]<=x<=a[1]


def section(d,e,z,bits=32,side=None):
    # d,e,z are certified boxes of d+e=1 and |z|^2=d*e.
    # A branch needs positive evidence, not a decision of d=e.
    if side is None:side='north' if d[0]>=Q(1,4) else 'south' if e[0]>=Q(1,4) else None
    if side not in ('north','south'):raise ValueError('no positive chart admitted')
    pivot=d if side=='north' else e
    r=sqrt_box(pivot,bits)
    if r[0]<=0:raise ValueError('root precision insufficient')
    real=(r,point(0));other=tuple(div(x,r) for x in (conj(z) if side=='north' else z))
    return side,(real,other) if side=='north' else (other,real)


def transition(d,e,z,bits=32):
    r=sqrt_box(mul(d,e),bits)
    return tuple(div(x,r) for x in z)


def rational(z):return S.expand(z)
def sign(z):
    if not z.is_Rational:raise ValueError('rational path lift required')
    return 1 if z>0 else -1 if z<0 else 0


def path_lift(sample,m,L,eps,closed=False,max_samples=4097):
    # On [0,1]: true path norm >=m, Lipschitz L, Euclidean oracle error <=eps.
    # A closed-path witness is supplied by the source, not inferred from samples.
    m,L,eps=map(Q,(m,L,eps))
    if m<=0 or L<0 or eps<0 or eps>m/8:raise ValueError('path admission')
    n=max(1,ceil(4*L/m))
    if n+1>max_samples:raise ValueError('sample budget')
    a=[rational(sample(Q(i,n))) for i in range(n+1)]
    if any(not (S.re(z).is_Rational and S.im(z).is_Rational) for z in a):
        raise ValueError('rational sample required')
    if closed:
        # Both endpoints represent the same true point, use one oracle value.
        a[-1]=a[0]
    out=(S.S.One,0)
    for x,y in zip(a,a[1:]):
        if x==0 or y==0:raise ValueError('zero sample')
        r=rational(y*S.conjugate(x)/(x*S.conjugate(x)))
        if sign(S.re(r))<=0:raise ValueError('uncertified local arc')
        out=multiply(out,(r,0),rational,sign)
    if closed:assert out[0]==1
    return {'ratio':out[0],'turns':out[1],'angle_error':Q(0) if closed else 2*eps/(m-eps),
            'samples':n+1,'uniform_polygon_error':eps+L/n}


def rotation_sample(theta,eps,max_terms=512):
    # Taylor integral remainder for exp(i*theta) has norm <= |theta|^n/n!.
    theta,eps=Q(theta),Q(eps)
    if eps<=0:raise ValueError('positive phase error required')
    x,y=Q(1),Q(0);a,b=x,y;bound=Q(1)
    for n in range(1,max_terms+1):
        bound*=abs(theta)/n
        if bound<=eps/2:
            # Round the two coordinates to a dyadic mesh with total error <=eps/2.
            d=1
            while Q(2,d)>eps/2:d*=2
            return S.Rational(round(a*d),d)+S.I*S.Rational(round(b*d),d)
        x,y=-y*theta/n,x*theta/n;a+=x;b+=y
    raise ValueError('phase Taylor budget')


def loewner_transition_lift(rate_box,T,eps=Q(1,2**16),max_samples=4097):
    # The normalized Hopf transition ratio is exp(-i*a*T*t).
    lo,hi=map(Q,rate_box);T,eps=Q(T),Q(eps)
    if lo>hi or T<0 or eps<=0 or T*(hi-lo)/2>eps/2:
        raise ValueError('rate box not admitted')
    rate=(lo+hi)/2
    return path_lift(lambda t:rotation_sample(-rate*T*t,eps/2),Q(1),T*max(abs(lo),abs(hi)),eps,max_samples=max_samples)


def circle(t):
    # Four rational Cayley arcs, speed <=8 on [0,1].
    k=min(3,int(4*t));u=4*t-k
    return rational(S.I**k*((1-u*u)+2*S.I*u)/(1+u*u))


def main():
    for k in range(-12,13):
        w=Q(k,5);d=1/(1+w*w);e=1-d;z=(point(w*d),point(0))
        db,eb=point(d),point(e)
        side,xy=section(db,eb,z)
        assert contains(add(norm(xy[0]),norm(xy[1])),1)
        assert all(contains(t,v) for t,v in zip(cmul(xy[0],conj(xy[1])),(w*d,0)))
        if e:
            _,north=section(db,eb,z,side='north');_,south=section(db,eb,z,side='south')
            tau=transition(db,eb,z);assert contains(norm(tau),1)
            for x,y in zip(north,south):
                for a,b in zip(cmul(x,tau),y):assert max(a[0],b[0])<=min(a[1],b[1])
    # Both poles and uncertain equator; choose a strictly positive lower bound.
    assert section(point(0),point(1),(point(0),point(0)))[0]=='south'
    assert section((Q(49,100),Q(51,100)),(Q(49,100),Q(51,100)),(point(Q(1,2)),point(0)))[0]=='north'
    for k in (-3,-2,-1,0,1,2,3):
        path=lambda t:circle((k*t)%1)
        r=path_lift(path,Q(1),Q(8*abs(k)),Q(0),closed=True)
        assert r['turns']==k and r['uniform_polygon_error']<=Q(1,4)
        # A deliberately perturbed rational sample, still within certified error.
        noisy=lambda t:rational(path(t)+S.Rational(1,100)*(1+S.I))
        r=path_lift(noisy,Q(1),Q(8*abs(k)),Q(1,50),closed=True)
        assert r['turns']==k
    # Open path ending on the principal cut: retain lifted value + uncertainty.
    r=path_lift(lambda t:circle(t/2),Q(1),Q(4),Q(0))
    assert r['ratio']==-1 and r['turns']==0
    r=path_lift(lambda t:circle(1-t/2),Q(1),Q(4),Q(0))
    assert r['ratio']==-1 and r['turns']==-1
    try:path_lift(circle,Q(1),Q(8),Q(0),max_samples=2)
    except ValueError:pass
    else:raise AssertionError('budget refusal missing')
    for a,k in ((-20,3),(-7,1),(0,0),(7,-1),(20,-3)):
        r=loewner_transition_lift((Q(a),Q(a)),1)
        assert r['turns']==k and r['angle_error']<Q(1,1000)
    r=loewner_transition_lift((Q(7)-Q(1,2**20),Q(7)+Q(1,2**20)),1)
    assert r['turns']==-1
    try:loewner_transition_lift((Q(6),Q(8)),1)
    except ValueError:pass
    else:raise AssertionError('rate uncertainty refusal missing')
    print('PASS 25 atlas bases, overlap and pole/uncertain controls; 14 exact/noisy closed lifts; 2 branch-cut open lifts; 6 Loewner rotation lifts; budget/rate refusals')


if __name__=='__main__':main()
