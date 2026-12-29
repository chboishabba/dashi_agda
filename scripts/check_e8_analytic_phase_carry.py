"""JMD/DASHI independent rational Machin/Taylor and monomial controls.
Uses the existing higher-root and phase reference owners, not kernel execution.
"""
from fractions import Fraction as Q
from check_e8_higher_root_pleccative import shift, scalar, add, encode, decode
from check_hopf_constructive_atlas_path import rotation_sample, S

EPS=Q(1,2**40)
I128_MIN=-(1<<127)
I128_MAX=(1<<127)-1

def atan_bounds(d,n=24):
    a=sum((Q((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(n)),Q(0))
    b=a+Q((-1)**n,(2*n+1)*d**(2*n+1))
    return min(a,b),max(a,b)

def pi_bounds():
    a,b=atan_bounds(5);c,d=atan_bounds(239)
    return 16*a-4*d,16*b-4*c

def cadd(a,b):return a[0]+b[0],a[1]+b[1]
def cmul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def csub(a,b):return a[0]-b[0],a[1]-b[1]
def norm(a):return a[0]**2+a[1]**2

def sample(k,order):
    lo,hi=pi_bounds();q=Q(2*(k%order),order)
    assert q*(hi-lo)/2<=EPS/2
    v=rotation_sample(q*(lo+hi)/2,EPS/2)
    return Q(S.re(v)),Q(S.im(v))

def eval_at(a,roots,e=0):
    out=(Q(0),Q(0));order=len(roots)
    for j,v in enumerate(a):
        x,y=roots[(j+e)%order];out=cadd(out,(v*x,v*y))
    return out

def add_monomial(a,e,v,order):
    j=e%order;h=order//3
    changes=((j,v),) if j<len(a) else ((j-2*h,-v),(j-h,-v))
    writes=[(k,a[k]+x) for k,x in changes]
    if any(x<I128_MIN or x>I128_MAX for _,x in writes):raise OverflowError
    for k,x in writes:a[k]=x
    return len(writes)

def main():
    roots={order:[sample(k,order) for k in range(order)] for order in (1,3,9,27,81,243)}
    separation=carry=tower=monomials=writes=0
    for order,R in roots.items():
        for k in range(1,order):
            # Certified separation: true distance >= sample distance - EPS.
            assert norm(csub(R[k],(1,0)))>(Q(2,order)+EPS)**2;separation+=1
        if order>1:
            z=R[1];p=cmul(cmul(z,z),z)
            # product error <= (1+eps)^3-1, plus previous sample error
            assert norm(csub(p,roots[order//3][1%(order//3)]))<=((1+EPS)**3-1+EPS)**2
            assert R[order//3]==roots[3][1];tower+=1
        a=list(scalar(0,order));b=tuple(a)
        for e in range(order):
            v=e%13-6;writes+=add_monomial(a,e,v,order)
            b=add(b,shift(scalar(v,order),e,order));assert tuple(a)==b;monomials+=1
        for seed in range(3):
            a=tuple((j*19+seed*7)%31-15 for j in range(len(scalar(0,order))))
            for e in range(order):
                b=decode(encode(shift(a,e,order),order),order)
                err=EPS*(sum(map(abs,a))+sum(map(abs,b)))
                assert norm(csub(eval_at(a,R,e),eval_at(b,R)))<=err**2;carry+=1
    a=list(scalar(0,9));a[3]=I128_MIN;before=a[:]
    try:add_monomial(a,6,1,9)
    except OverflowError:assert a==before
    else:raise AssertionError('non-atomic overflow')
    print(f'PASS {separation} certified nontrivial roots; {tower} analytic tower controls; {carry} analytic carry enclosures; {monomials} direct monomials ({writes} coefficient writes); atomic refusal')
if __name__=='__main__':main()
