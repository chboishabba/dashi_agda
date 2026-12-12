#!/usr/bin/env python3
"""Exact rational first-shell averaged Wilson external Taylor at a sign node.
Uses original lifted chart, rational matrix inverse and explicit square-free BCH.
Formal t=i*p; all integer tensor operations have checked overflow bounds.
A finite node/grid is not an infinite-volume beta or a generated L>2 proof.
"""
import argparse,json
from fractions import Fraction as Q
from math import gcd,lcm,factorial
import numpy as np
import sympy as S
from check_ym_mixed_wave_generated import Lift
from check_ym_lifted_directed_strip import rows
from check_ym_exact_external_alias_taylor import jets,mul,sharp,inv,const,eq

LIM=2**63-1

def mx(a):return max(abs(int(a.min())),abs(int(a.max()))) if a.size else 0

def check(n):assert n<=LIM,'int64 exact tensor overflow budget'

class R:
    def __init__(self,n,d=1):
        self.n=np.asarray(n,dtype=np.int64);self.d=int(d);assert self.d>0
        if self.d!=1:
            g=gcd(self.d,int(np.gcd.reduce(self.n.ravel(),initial=0)))
            if g>1:self.n=self.n//g;self.d//=g
    def __add__(a,b):
        d=lcm(a.d,b.d);u=d//a.d;v=d//b.d
        check(mx(a.n)*u+mx(b.n)*v);return R(a.n*u+b.n*v,d)
    def __neg__(a):return R(-a.n,a.d)
    def __sub__(a,b):return a+-b
    def __mul__(a,b):
        if not isinstance(b,R):
            b=Q(b);check(mx(a.n)*abs(b.numerator));return R(a.n*b.numerator,a.d*b.denominator)
        check(mx(a.n)*mx(b.n));return R(a.n*b.n,a.d*b.d)
    def sum(a,axis):
        check(mx(a.n)*a.n.shape[axis]);return R(a.n.sum(axis=axis),a.d)
    def mean(a,axis):return a.sum(axis)*Q(1,a.n.shape[axis])
    def at(a,key):return R(a.n[key],a.d)
    def cross(a,b):
        check(2*mx(a.n)*mx(b.n));return R(np.cross(a.n,b.n),a.d*b.d)
    def matrix(a):return S.Matrix(a.n.tolist())/a.d
    @staticmethod
    def from_matrix(a):
        d=lcm(*(int(x.q) for x in a));n=[int(x*d) for x in a];check(max(map(abs,n),default=0));return R(np.array(n,np.int64).reshape(a.shape),d)

# Taylor tuples, with sparse multivariate square-free label masks.
def constR(a):return (a,R(np.zeros_like(a.n)),R(np.zeros_like(a.n)))
def jadd(a,b):return tuple(x+y for x,y in zip(a,b))
def jscale(a,c):return tuple(x*c for x in a)
def jmap(a,f):return tuple(f(x) for x in a)
def jmul(a,b,op=lambda x,y:x*y):
    out=[]
    for n in range(3):
        terms=[op(a[i],b[n-i]) for i in range(n+1)];v=terms[0]
        for t in terms[1:]:v=v+t
        out.append(v)
    return tuple(out)
def plus(a,b):
    c=dict(a)
    for k,v in b.items():c[k]=jadd(c[k],v) if k in c else v
    return c
def scale(a,s):return {k:jscale(v,s) for k,v in a.items()}
def bracket(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j or (i|j).bit_count()>3:continue
            k=i|j;z=jmul(x,y,R.cross);out[k]=jadd(out[k],z) if k in out else z
    return out
def bch(a,b):
    h=bracket(a,b);return plus(plus(plus(a,b),h),scale(plus(bracket(a,h),scale(bracket(b,h),-1)),Q(1,3)))

def phase(sh,flags,v):
    signs=1-2*(np.sum(sh*np.array(flags),axis=-1)%2);v=Q(v);d=sh[...,0]
    return tuple(R((signs*d**j*v.numerator**j)[...,None,None,None],v.denominator**j*factorial(j)) for j in range(3))

def motion(angles,n):
    return {k:(tuple(sum(a[0][j] for i,a in enumerate(angles) if k>>i&1)%2 for j in range(4)),sum((a[1] for i,a in enumerate(angles) if k>>i&1),Q(0))) for k in range(1,1<<n)}

def colour(a,c):
    # a has spatial/parameter axes; colour always last.
    return R(a.n[...,None]*np.eye(3,dtype=np.int64)[c],a.d)

class Exact:
    def __init__(self):
        self.lift=Lift(1);self.ch=self.lift.ch;self.U,self.V,self.A,self.B=rows(self.lift)
        self.cache={}
    def symbols(self,flags,v):
        key=(tuple(flags),Q(v))
        if key not in self.cache:
            a=jets(self.A,45,*key);b=jets(self.B,4,*key);H=mul(sharp(a),a);G=inv(H)
            assert eq(mul(H,G),const(S.eye(45)))
            T=[-x for x in mul(mul(G,sharp(a)),b)];self.cache[key]=(G,T)
        return self.cache[key]
    def external(self,p,v,q=None):
        q=const(S.eye(4)[:,1]) if q is None else q;G,T=self.symbols(p,v);v=mul(T,q)
        return tuple(colour(R.from_matrix(a).at((slice(None),0)).at((slice(None),None,None)),2) for a in v),tuple(colour(R.from_matrix(a).at((slice(None),0)).at((slice(None),None,None)),2) for a in q)
    def fine(self,v,q,mom):
        ch=self.ch
        def scatter(a):
            n=np.zeros((ch.E+1,)+a.n.shape[1:],dtype=np.int64);n[ch.free]=a.n;return R(n,a.d)
        x={k:jmap(a,scatter) for k,a in v.items()}
        l1={k:jmap(a,lambda z:z.at(ch.l1)) for k,a in x.items()};l2={k:jmap(a,lambda z:z.at(ch.l2)) for k,a in x.items()}
        r={k:jmul(jmap(a,lambda z:z.at(ch.r)),phase(self.lift.rshift,*mom[k])) for k,a in x.items()};lx=bch(l1,l2)
        qq={k:jscale(jmap(a,lambda z:z.at((slice(None),None))),-1) for k,a in q.items()};w={}
        for degree in (1,2,3):
            res=bch(bch(bch(lx,{k:jmap(a,lambda z:z.at((slice(None),None))) for k,a in w.items()}),r),qq)
            for k,z in res.items():
                if k.bit_count()==degree:w[k]=jscale(jmap(z,lambda a:a.mean(1)),-1)
        def pivot(a):
            n=np.concatenate((a.n,np.zeros((1,)+a.n.shape[1:],dtype=np.int64)),axis=0);return R(n[ch.cross],a.d)
        return bch({k:jmap(a,lambda z:z.at(slice(None,ch.E))) for k,a in x.items()},{k:jmap(a,pivot) for k,a in w.items()})
    def curvature(self,u,mom):
        f=[{k:jscale(jmul(jmap(a,lambda z:z.at(self.ch.faces[:,i])),phase(self.lift.fshift[:,i],*mom[k])),sgn) for k,a in u.items()} for i,sgn in enumerate((1,1,-1,-1))]
        return bch(bch(bch(*f[:2]),f[2]),f[3])
    def block(self,k,quartic=False,c=0,p=(0,0,0,0),v=Q(1),q=None):
        zero=(0,0,0,0);p=tuple(p);k=tuple(k);n=4 if quartic else 3;target=(1<<n)-1
        qq=const(S.eye(4)[:,1]) if q is None else q;minusq=[(-1)**j*x for j,x in enumerate(qq)]
        e,f=self.external(p,v,qq);v0={1:e};q0={1:f}
        if quartic:
            e,f=self.external(p,-v,minusq);v0[2]=e;q0[2]=f
            angles=[(p,v),(p,-v),(k,Q(0)),(k,Q(0))];xb,yb=4,8
        else:
            angles=[(p,v),(tuple((a-b)%2 for a,b in zip(k,p)),-v),(k,Q(0))];xb,yb=2,4
        eye=np.eye(45,dtype=np.int64)
        v0[xb]=constR(colour(R(eye[:,:,None]),c if quartic else 1));v0[yb]=constR(colour(R(eye[:,None,:]),c if quartic else 0))
        mom=motion(angles,n);u=self.fine(v0,q0,mom);f=self.curvature(u,mom)
        def dotmask(a,b,mask):
            z=None
            for i,x in a.items():
                j=mask^i
                if i&mask!=i or j not in b:continue
                val=jmap(jmul(x,b[j]),lambda a:a.sum(-1));z=val if z is None else jadd(z,val)
            return z
        result=jscale(jmap(dotmask(f,f,target),lambda a:a.sum(0)),Q(1,2))
        if quartic:
            f1={k:a for k,a in f.items() if k.bit_count()==1}
            for i in range(1,target):
                if i.bit_count()==2:result=jadd(result,jscale(jmap(jmul(dotmask(f1,f1,i),dotmask(f1,f1,target^i)),lambda a:a.sum(0)),Q(-1,24)))
            result=jscale(result,Q(1,2))
        return [a.matrix().T for a in result]
    def haar(self,p=(0,0,0,0),v=Q(1),q=None):
        vv,_=self.external(p,v,q);ch=self.ch
        def scatter(a):
            n=np.zeros((ch.E+1,1,1,3),dtype=np.int64);n[ch.free]=a.n;return R(n,a.d)
        x=jmap(vv,scatter);l=jadd(jmap(x,lambda z:z.at(ch.l1)),jmap(x,lambda z:z.at(ch.l2)))
        r=jmul(jmap(x,lambda z:z.at(ch.r)),phase(self.lift.rshift,p,v));lbar=tuple(z*((-1)**j) for j,z in enumerate(l));vbar=tuple(z*((-1)**j) for j,z in enumerate(vv))
        a=jscale(jmap(jmul(vbar,vv),lambda z:z.sum(-1).sum(0)),Q(1,3))
        b=jscale(jmap(jadd(jmap(jmul(lbar,r),lambda z:z.mean(1)),jscale(jmul(jmap(lbar,lambda z:z.mean(1)),jmap(r,lambda z:z.mean(1))),-1)),lambda z:z.sum(-1).sum(0)),4)
        return [Q(int(z.n.item()),z.d) for z in jadd(a,b)]
    def run(self,k,p=(0,0,0,0),v=Q(1),q=None):
        G,_=self.symbols(k,Q(0));other,_=self.symbols(tuple((a-b)%2 for a,b in zip(k,p)),-v)
        B=self.block(k,p=p,v=v,q=q);print('exact cubic',k,flush=True)
        R0=self.block(k,True,0,p,v,q);Z=self.block(k,True,2,p,v,q);print('exact quartic',k,flush=True)
        td=[Q(S.trace(x))/2 for x in mul(G,[2*a+b for a,b in zip(R0,Z)])];bubble=[-Q(S.trace(x))/2 for x in mul(mul(mul(G,B),other),sharp(B))];haar=self.haar(p,v,q)
        # convert t=ip coefficients to physical even p powers; odd trace vanishes at sign node.
        assert td[1]==bubble[1]==haar[1]==0
        return {'node':list(k),'tadpole':[str(td[0]),'0',str(-td[2])],'bubble':[str(bubble[0]),'0',str(-bubble[2])],'haar':[str(haar[0]),'0',str(-haar[2])],'total':[str(td[0]+bubble[0]+haar[0]),'0',str(-td[2]-bubble[2]-haar[2])]}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--flags',nargs=4,type=int,default=[0]*4);a=p.parse_args();assert all(x in (0,1) for x in a.flags)
    out=Exact().run(tuple(a.flags));print(json.dumps(out),flush=True)
    if a.flags==[0]*4:assert abs(float(Q(out['total'][2]))-.28743489583332615)<1e-10
    print('PASS exact rational averaged first-shell Taylor node',flush=True)
