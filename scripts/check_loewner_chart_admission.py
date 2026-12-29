"""JMD/DASHI: stationary chart-range and constructive inverse certificates.
Classical Koenigs, Baker and Rouche retain credit. Exact arithmetic verifies
admission; floating Newton is solely a proposal generator. Not a proof kernel.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt,lcm
import multiprocessing as mp
import sympy as S
from sympy.polys.numberfields import to_number_field
from check_loewner_algebraic_phase import (
    Unknown,simp,zero,sg,box,combine,compare,difference,phase,
    boundary_roots,chart_factors,add,mul,scale)


def admitted_algebraic(x):
    if not isinstance(x,(S.Expr,int,Q)) or isinstance(x,bool):
        raise ValueError('typed algebraic expression required')
    x=S.sympify(x)
    if x.has(S.Float) or x.is_algebraic is not True or x.is_finite is not True:
        raise ValueError('exact finite algebraic input required')
    return x


def validate(drivers):
    if not drivers:raise ValueError('nonempty source required')
    out=[]
    for z,b in drivers:
        z,b=admitted_algebraic(z),admitted_algebraic(b)
        if b.is_real is not True or sg(b)<=0 or not zero(z*S.conjugate(z)-1):
            raise ValueError('positive real weights and unit sites required')
        if any(zero(z-p) for p,_ in out):raise ValueError('distinct sites required')
        out.append((z,b))
    return out


def modulus(z):return simp(S.sqrt(simp(z*S.conjugate(z))))

@lru_cache(None)
def log_unit(x,n):
    assert 1<=x<=2
    t=(x-1)/(x+1)
    v=2*sum((t**(2*k+1)/Q(2*k+1) for k in range(n)),Q(0))
    return v,v+2*t**(2*n+1)/(Q(2*n+1)*(1-t*t))

@lru_cache(None)
def log_q(x,n):
    assert x>0
    k=0
    while x<1:x*=2;k-=1
    while x>2:x/=2;k+=1
    return add(log_unit(x,n),scale(log_unit(Q(2),n),k))


def log_box(terms,n):
    result=(Q(0),Q(0))
    for c,z in terms:
        l,u=box(z,2*n+8)
        if l<=0:raise Unknown('positive logarithm enclosure required')
        result=add(result,mul(box(c,2*n+8),(log_q(l,n)[0],log_q(u,n)[1])))
    return result


def log_rational_zero(terms):
    den=lcm(*(int(S.Rational(c).q) for c,z in terms))
    return zero(S.prod(z**int(c*den) for c,z in terms if c)-1)


def log_zero(terms):
    terms=combine(terms)
    if not terms:return True
    if all(c.is_Rational for c,z in terms):return log_rational_zero(terms)
    theta=to_number_field([c for c,z in terms]);d=theta.minpoly.degree();rows=[]
    for c,z in terms:
        a=list(map(S.Rational,to_number_field(c,theta).native_coeffs()))
        rows.append([S.S.Zero]*(d-len(a))+a)
    return all(log_rational_zero([(a[k],z) for a,(_,z) in zip(rows,terms)]) for k in range(d))


def log_compare(terms,max_n=128):
    terms=combine([(admitted_algebraic(c),admitted_algebraic(z)) for c,z in terms])
    if any(c.is_real is not True or z.is_real is not True or sg(z)<=0 for c,z in terms):
        raise ValueError('real coefficients and positive algebraic log arguments required')
    for n in (8,16):
        if n<=max_n:
            a,b=log_box(terms,n)
            if a>0:return 1
            if b<0:return -1
    if log_zero(terms):return 0
    for n in (32,64,128,256):
        if n<=max_n:
            a,b=log_box(terms,n)
            if a>0:return 1
            if b<0:return -1
    raise Unknown('log magnitude budget')


def chart_range(drivers,factors,w,max_n=128):
    """Exact point admission, only with validated factors. No inverse algebraicity."""
    w=admitted_algebraic(w)
    if zero(w):return 'inside'
    target=[(S.S.One,w)]
    for z,_ in drivers:
        endpoint=phase(factors,z)
        if any(compare(difference(endpoint,target,k),max_n)==0 for k in (-1,0,1)):
            terms=[(S.S.One,modulus(w))]+[(g,modulus(1-z/p)) for p,g in factors]
            v=log_compare(terms,max_n)
            if v>=0:return 'boundary' if v==0 else 'outside'
    return 'inside'


# Rational complex balls, with dyadic outward rounding at every operation.
def cadd(a,b):return a[0]+b[0],a[1]+b[1]
def cmul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def cscale(a,k):return a[0]*k,a[1]*k
def normup(a,bits=64):
    v=a[0]*a[0]+a[1]*a[1];d=1<<bits
    return Q(isqrt(v.numerator*d*d//v.denominator)+1,d)

def ceil_q(x,d):return Q(-((-x*d)//1),d)

@dataclass(frozen=True)
class Ball:
    c: tuple
    e: Q=Q(0)

class Arithmetic:
    def __init__(self,bits=512):self.bits=bits;self.d=1<<bits
    def make(self,c,e=Q(0)):
        v=tuple(Q(round(x*self.d),self.d) for x in c)
        return Ball(v,ceil_q(e+sum(abs(x-y) for x,y in zip(c,v)),self.d))
    def alg(self,z):
        a,b=simp(z).as_real_imag();u,v=box(a,self.bits);p,q=box(b,self.bits)
        return self.make(((u+v)/2,(p+q)/2),(v-u+q-p)/2)
    def add(self,a,b):return self.make(cadd(a.c,b.c),a.e+b.e)
    def mul(self,a,b):
        # L1 center bounds the Euclidean magnitude; errors are Euclidean.
        e=sum(map(abs,a.c))*b.e+sum(map(abs,b.c))*a.e+a.e*b.e
        return self.make(cmul(a.c,b.c),e)
    def scale(self,a,k):return self.make(cscale(a.c,k),a.e*abs(k))

Z=Ball((Q(0),Q(0)));ONE=Ball((Q(1),Q(0)))

def chart_coefficients(drivers,N,bits=512):
    """Original Schroeder recurrence with exact algebraic inputs enclosed."""
    A=Arithmetic(bits); B=sum(b for _,b in drivers)
    sites=[A.alg(S.conjugate(z)) for z,b in drivers]
    weights=[A.alg(simp(b/B)) for z,b in drivers]
    powers=[ONE]*len(sites);q=[Z];h=[Z,ONE]
    for k in range(1,N):
        powers=[A.mul(p,z) for p,z in zip(powers,sites)]
        v=Z
        for p,b in zip(powers,weights):v=A.add(v,A.mul(p,b))
        q.append(A.scale(v,Q(2)))
    for n in range(2,N+1):
        v=Z
        for k in range(1,n):v=A.add(v,A.scale(A.mul(q[k],h[n-k]),Q(n-k,n-1)))
        h.append(A.scale(v,Q(-1)))
    return A,h


def proposal(h,w):
    """Untrusted float continuation; final ball is checked independently."""
    c=[complex(float(z.c[0]),float(z.c[1])) for z in h]
    def eval_at(z):
        v=0j;d=0j
        for a in reversed(c):d=d*z+v;v=v*z+a
        return v,d
    target=complex(float(w.c[0]),float(w.c[1]));z=0j
    for j in range(1,17):
        t=target*j/16
        for _ in range(24):
            v,d=eval_at(z);r=v-t
            if abs(r)<1e-14:break
            if abs(d)<1e-14:return None
            step=r/d
            for k in range(24):
                zz=z-step/(2**k)
                if abs(zz)<.98 and abs(eval_at(zz)[0]-t)<abs(r):z=zz;break
            else:return None
        else:return None
    return Q(z.real),Q(z.imag)


def eval_chart(A,h,z):
    r=normup(z,A.bits)
    if r>=1:raise Unknown('chart disk gate')
    v=Z
    for c in reversed(h):v=A.add(A.mul(v,Ball(z)),c)
    N=len(h)-1
    tail=r**(N+1)*(N+1-N*r)/(1-r)**2
    return Ball(v.c,v.e+tail)


def certify(A,h,w,z,epsilon):
    """All targets in w's Euclidean ball have one preimage in B(z,epsilon)."""
    R=normup(z,A.bits)+epsilon
    if R>=1 or epsilon<=0:return None
    H=(4+2*R)/(1-R)**4
    m=(1-R)/(1+R)**3
    v=eval_chart(A,h,z)
    residual=normup(cadd(v.c,cscale(w.c,-1)),A.bits)+v.e+w.e
    margin=m*epsilon-H*epsilon**2/2-residual
    if margin<=0:return None
    return {'center':z,'radius':epsilon,'margin':margin,'target':w}


def inverse_ball(drivers,w,tolerance=Q(1,10**7),N=96,bits=512):
    if not isinstance(w,Ball) or w.e<0 or tolerance<=0:raise ValueError('invalid ball/tolerance')
    A,h=chart_coefficients(drivers,N,bits)
    z=proposal(h,w)
    if z is None:return None
    # A smaller disk may certify when the caller's tolerance is overly large.
    for j in range(12):
        result=certify(A,h,w,z,tolerance/(2**j))
        if result is not None:return result
    return None


def reconstruct(drivers,w,tolerance=Q(1,10**7),N=96,bits=512,max_n=128):
    drivers=validate(drivers)
    if not isinstance(tolerance,Q) or tolerance<=0 or not isinstance(N,int) or not 2<=N<=512 or not isinstance(bits,int) or not 64<=bits<=2048:
        raise ValueError('invalid inverse resource/tolerance admission')
    if isinstance(w,Ball):
        if w.e<0 or any(not isinstance(v,Q) for v in w.c) or not isinstance(w.e,Q):raise ValueError('rational ball required')
        cert=inverse_ball(drivers,w,tolerance,N,bits)
        return ('inside',cert) if cert else ('unknown','inverse enclosure budget')
    w=admitted_algebraic(w)
    cert=inverse_ball(drivers,Arithmetic(bits).alg(w),tolerance,N,bits)
    if cert:return 'inside',cert
    factors=chart_factors(drivers,boundary_roots(drivers))
    status=chart_range(drivers,factors,w,max_n)
    if status!='inside':return status,None
    return 'unknown','inside proven; inverse enclosure budget'


def worker(pipe,args,kwargs):
    try:pipe.send(reconstruct(*args,**kwargs))
    except ValueError as e:pipe.send(('invalid',str(e)))
    except (Unknown,ArithmeticError,NotImplementedError,TypeError) as e:pipe.send(('unknown',str(e)))
    except Exception as e:pipe.send(('unknown','backend error: '+type(e).__name__))
    finally:pipe.close()


def supervised(drivers,w,seconds=30,**kwargs):
    """Trusted typed Python values only, not an untrusted expression parser."""
    if seconds<=0:return 'unknown','wall budget'
    ctx=mp.get_context('spawn');rx,tx=ctx.Pipe(False)
    p=ctx.Process(target=worker,args=(tx,(drivers,w),kwargs));p.start();tx.close()
    try:
        if not rx.poll(seconds):return 'unknown','wall budget'
        try:return rx.recv()
        except EOFError:return 'unknown','worker exited without receipt'
    finally:
        rx.close();p.join(.1)
        if p.is_alive():p.terminate();p.join(.2)
        if p.is_alive():p.kill();p.join()
        p.close()


def main():
    assert log_compare([(S.sqrt(2),S.Integer(2)),(-S.sqrt(2)/2,S.Integer(4))])==0
    assert log_compare([(S.sqrt(2),S.Integer(2)),(-S.sqrt(3),S.Integer(2))])==-1
    D=[(S.S.One,S.S.One)];F=chart_factors(D,boundary_roots(D))
    for w,expected in [(S.Rational(1,8),'inside'),(S.Rational(1,4),'boundary'),(S.Rational(1,2),'outside'),(-S.S.One,'inside'),(S.I,'inside')]:
        assert chart_range(D,F,w)==expected
    # Known physical preimages, independently formed from the exact chart.
    for z in [S.Rational(1,4),-S.Rational(1,4),S.Rational(1,5)+S.I/5]:
        w=z/(1+z)**2
        status,cert=reconstruct(D,w,N=72)
        assert status=='inside',status
        a,b=z.as_real_imag();c=cert['center'];e=cert['radius']
        assert (Q(a)-c[0])**2+(Q(b)-c[1])**2<e**2
        assert cert['margin']>0
    # General non-antipodal and algebraic driver inputs; algebraic chart target.
    for drivers in [[(S.S.One,S.S.One),(S.I,S.Integer(2))],
                    [(S.S.One,S.sqrt(2)),((1+S.I)/S.sqrt(2),S.S.One)]]:
        drivers=validate(drivers);w=Arithmetic(384).alg((S.sqrt(2)+S.I)/16)
        cert=inverse_ball(drivers,w,N=72,bits=384)
        assert cert and cert['margin']>0
    status,cert=reconstruct(D,Ball((Q(1,8),Q(1,32)),Q(1,10**10)),N=72)
    assert status=='inside' and cert['target'].e>0
    assert reconstruct(D,Ball((Q(1,8),Q(0)),Q(1,10)),N=48)[0]=='unknown'
    assert supervised(D,S.Rational(1,2),seconds=10)[0]=='outside'
    assert supervised([(S.Float(1),S.S.One)],S.Rational(1,8),seconds=10)[0]=='invalid'
    assert supervised(D,S.Rational(1,8),seconds=.001)[0]=='unknown'
    assert supervised(D,'1/8',seconds=10)[0]=='invalid'
    print('PASS 2 log identities; 5 chart-range cases; 6 inverse-ball certificates; wide-ball, invalid-input and wall-budget refusals')
if __name__=='__main__':main()
