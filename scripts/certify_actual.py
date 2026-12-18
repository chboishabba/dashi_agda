#!/usr/bin/env python3
"""Attach actual Laurent BCH vertex checkpoint to signed residual certificate.
Exact common-denominator integer polynomial convolutions, formal t=i*p.
"""
from verify_nodes import *
from math import isqrt
from collections import defaultdict

def pack(a):
    d=lcm(*(int(v.q) for m in a.values() for v in m));return ({k:np.array([int(v*d) for v in m],dtype=np.int64).reshape(m.shape) for k,m in a.items()},d)
def norm(a):
    return max((mx(m) for m in a[0].values()),default=0)
def addp(a,b):
    A,d=a;B,e=b;f=lcm(d,e);u=f//d;v=f//e;cap(norm(a)*u+norm(b)*v)
    C={k:m*u for k,m in A.items()}
    for k,m in B.items():C[k]=C[k]+v*m if k in C else v*m
    return ({k:m for k,m in C.items() if np.any(m)},f)
def sc(a,s):
    s=Q(s);cap(norm(a)*abs(s.numerator));return ({k:m*s.numerator for k,m in a[0].items()},a[1]*s.denominator)
def prodp(a,b):
    A,d=a;B,e=b;C={}
    for k,m in A.items():
        for l,n in B.items():
            r=tuple(x+y for x,y in zip(k,l));cap(m.shape[1]*mx(m)*mx(n)+(mx(C[r]) if r in C else 0));v=m@n;C[r]=C[r]+v if r in C else v
    return ({k:m for k,m in C.items() if np.any(m)},d*e)
def pair(a,b):
    A,d=a;B,e=b
    return Q(sum(sum(int(x)*int(y) for x,y in zip(m.ravel(),B[k].ravel())) for k,m in A.items() if k in B),d*e)
def pc(a):
    A,d=a
    return Q(sum(max(max(sum(abs(int(x)) for x in row) for row in m),max(sum(abs(int(x)) for x in col) for col in m.T)) for m in A.values()),d)
def jmul(a,b):
    out=[]
    for j in range(3):
        x=({},1)
        for i in range(j+1):x=addp(x,prodp(a[i],b[j-i]))
        out.append(x)
    return out
def jpair(a,b,j):return sum(((-1)**i*pair(a[i],b[j-i]) for i in range(j+1)),Q(0))
def sqrt_up(q,den=10**8):
    n=(q.numerator*den**2+q.denominator-1)//q.denominator;z=isqrt(n);return Q(z+(z*z<n),den)
def split(a):return [pack({k[1:]:m for k,m in a.items() if k[0]==j}) for j in range(3)]
def pp(x):return float(x)

def run():
    out=json.loads(Path(sys.argv[1]).read_text());H=load(out['H']);B=split(assemble(out,'bubble'));C=split({k:2*v for k,v in assemble(out,'transverse').items()});Z0=split(assemble(out,'longitudinal'));C=[addp(x,y) for x,y in zip(C,Z0)]
    HL=split(H);HR=split({(j,)+d[1:]:m*Q((-d[1])**j,factorial(j)) for d,m in H.items() for j in range(3)})
    # Actual solve proposal X=s B, with a rational scalar chosen by the zeroth
    # Taylor-order variational objective. Compute A B once (all signed jets).
    AB=jmul(jmul(HL,B),HR);s0=pair(B[0],B[0])/pair(B[0],AB[0]);s=s0.limit_denominator(256);print('bubble step',s,flush=True)
    X=[sc(x,s) for x in B];AX=[sc(x,s) for x in AB];r=[addp(x,sc(y,-1)) for x,y in zip(B,AX)];rr=[sqrt_up(pair(x,x)) for x in r]
    m=Q(1,48)**2;l=list(map(pc,HL));h=list(map(pc,HR));c1=l[0]*h[1]+l[1]*h[0];c2=l[0]*h[2]+l[1]*h[1]+l[2]*h[0]
    # Convert t^2 to p^2 before applying the physical sign.
    val=-(2*jpair(B,X,2)-jpair(X,AX,2));err=(rr[1]**2+2*rr[0]*rr[2])/m+2*c1*rr[0]*rr[1]/m**2+(c1*c1/m**3+c2/m**2)*rr[0]**2
    # Actual scalar inverse proposal minimizes exact integrated residual norm.
    I=pack({Z:S.eye(45)});p0=pair(I,HL[0])/pair(HL[0],HL[0]);p=p0.limit_denominator(256);P=sc(I,p);L=addp(sc(P,2),sc(HL[0],-p*p));res=addp(I,sc(HL[0],-p));tv=-pair(C[2],L);te=pc(C[2])*pair(res,res)*48
    # Actual tadpole +1/2, bubble -1/2, Haar 33/64.
    mid=(tv-val)/2+Q(33,64);e=(err+te)/2
    print('tadpole step',p,'residual norm squared',pair(res,res),flush=True)
    print('actual integrated bubble p2 objective',val,'error',pp(err),flush=True)
    print('actual integrated tadpole p2 objective',tv,'error',pp(te),flush=True)
    print('actual directed total interval',pp(mid-e),pp(mid+e),'mid',pp(mid),flush=True)
    print('exact interval',mid-e,mid+e,flush=True)
    if '--owner' in sys.argv:
        import check_ym_loop_residual_certificate as owner
        # Reuse the existing receiver, substituting exact integer kernels for
        # the same Laurent operations. In t=i*p, physical jet_pair gains
        # i^n(-1)^k on its kth term; this receiver requests only n=2.
        names=('jet_mul','jet_pair','lp_add','lp_scale','lp_pair','lp_cap')
        saved={k:getattr(owner,k) for k in names}
        try:
            owner.jet_mul=jmul
            owner.jet_pair=lambda a,b,n: S.Rational(-jpair(a,b,n)) if n==2 else (_ for _ in ()).throw(ValueError(n))
            owner.lp_add=addp;owner.lp_scale=sc
            owner.lp_pair=lambda a,b:S.Rational(pair(a,b))
            owner.lp_cap=lambda a:S.Rational(pc(a))
            lo,hi=owner.bubble_certificate(HL,HR,B,X,S.Rational(1,48),S.Rational(1,48))
            assert (lo,hi)==(S.Rational(val-err),S.Rational(val+err))
        finally:
            for k,v in saved.items():setattr(owner,k,v)
        def unpack(a):return {k:S.Matrix(m.tolist())/a[1] for k,m in a[0].items()}
        # Keep tadpole on the original unmodified receiver, with physical C2.
        lo,hi=owner.tadpole_certificate(unpack(HL[0]),unpack(sc(C[2],-1)),unpack(P),S.Rational(1,48))
        assert (lo,hi)==(S.Rational(tv-te),S.Rational(tv+te))
        print('PASS existing owner bubble/tadpole receivers',flush=True)
    print('PASS actual coefficientwise residual attachment (not a useful sign interval)',flush=True)
if __name__=='__main__':run()
