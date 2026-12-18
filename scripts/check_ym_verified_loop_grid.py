#!/usr/bin/env python3
"""Directed first-shell grid enclosure, under IEEE binary64 dot-product model.
No trust in numerical inverse or libm. Exact rational Laurent input and roots
bounded by rational series. Batch caps bound BOTH row and column complex l1
norms. Assumes NumPy/BLAS binary64 arithmetic, no reduced precision/overflow.
"""
import argparse, hashlib, json, math
from fractions import Fraction as Q
from pathlib import Path
import numpy as np

# Conservative complex-dot error: 16u(k+4), including coefficient/phase
# conversion where used, with u=2^-53 and k <= 2025.
def eta(k):return 2.0**-49*(k+4)

def up(x):
    # For nonnegative expressions of <100 elementary arithmetic operations.
    y=float(x)*(1+2.0**-40)+2.0**-900
    assert math.isfinite(y) and y>=0
    return math.nextafter(y, math.inf)

def norm(a):
    assert a.shape[-1]<=45 and a.shape[-2]<=45 and np.isfinite(a).all()
    z=np.abs(a.real)+np.abs(a.imag)
    return up(max(float(z.sum(axis=-1).max()),float(z.sum(axis=-2).max())))

def add(a,b,sign=1):
    x,e=a;y,f=b
    return x+sign*y,up(e+f+eta(1)*(1+norm(x)+norm(y)))

def mul(a,b):
    x,e=a;y,f=b;n,m=norm(x),norm(y)
    return x@y,up(e*m+f*n+e*f+eta(x.shape[-1])*(1+n*m))

def adj(a):
    x,e=a;return x.conj().swapaxes(-1,-2),e

def tr(a,b):
    x,e=a;y,f=b;n,m=norm(x),norm(y);d=x.shape[-1]
    v=np.sum(x*y.swapaxes(-1,-2),axis=(-2,-1)).real
    return v,up(d*(e*m+f*n+e*f+eta(d*d)*(1+n*m)))

def atan_series(n):
    return sum((Q((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(40)),Q(0))

PI=16*atan_series(5)-4*atan_series(239)
assert Q(3)<PI<Q(22,7)
assert Q(16,81*5**81)+Q(4,81*239**81)<Q(1,2**180)
# Taylor remainder for |x| <= pi < 22/7.
assert Q(22,7)**64/math.factorial(64)<Q(1,2**170)

def roots(m):
    out=[]
    for j in range(m):
        x=2*PI*Q(j if 2*j<=m else j-m,m)
        re=sum(((-1)**l*x**(2*l)/math.factorial(2*l) for l in range(32)),Q(0))
        im=sum(((-1)**l*x**(2*l+1)/math.factorial(2*l+1) for l in range(32)),Q(0))
        out.append(complex(float(re),float(im)))
    # True phase error in complex l1 < 2^-50 including rational->binary64.
    return np.array(out)

def assemble(data,kind):
    # Same exact column owner/coverage as check_ym_corrected_loop_budget.
    from check_ym_corrected_loop_budget import assemble as source
    return source(data,kind)

def poly(a,phase=1):
    # a: integer Laurent shifts -> rational real matrices. phase in {1,i,-1}.
    ds=np.array(list(a),dtype=np.int64)
    assert 0<len(ds)<=128 and ds.shape[1]==4
    mats=np.array([[[float(Q(x)) for x in row] for row in a[k]] for k in a],dtype=np.float64)
    d=mats.shape[-1];assert mats.shape[1:]==(d,d) and d<=45
    cap=sum(norm(v) for v in mats)
    # 128 terms, rational coefficient rounding, phase approximation, complex dot;
    # include exact coefficient conversion and subnormal allowance in absolute pad.
    e=up(eta(len(ds))*(1+cap))
    def evaluate(idx,z):
        return phase*(z[(idx@ds.T)%len(z)]@mats.reshape(len(ds),-1)).reshape(-1,d,d),e
    return evaluate

def scale(a,f):return [[Q(x)*f for x in r] for r in a]

def source(data):
    H={tuple(k[1:]):a for k,a in data['H'] if k[0]==0}
    B=assemble(data,'bubble');T=assemble(data,'transverse');L=assemble(data,'longitudinal')
    zero=[[Q(0)]*45 for _ in range(45)]
    C={k[1:]:[[-2*x-y for x,y in zip(a,b)] for a,b in zip(T.get(k,zero),L.get(k,zero))] for k in T.keys()|L.keys() if k[0]==2}
    # physical p jets, not formal t=i*p coefficients
    return [poly(H),poly({k:scale(v,-k[0]) for k,v in H.items()},1j),poly({k:scale(v,-Q(k[0]**2,2)) for k,v in H.items()}),*[poly({k[1:]:v for k,v in B.items() if k[0]==j},(1,1j,-1)[j]) for j in range(3)],poly(C)]

def inverse_jet(h,h1,h2):
    P=np.linalg.inv(h[0]);P1=-P@h1[0]@P;P2=P@h1[0]@P@h1[0]@P-P@h2[0]@P
    I=np.eye(P.shape[-1]);p=(P,0.);p1=(P1,0.);p2=(P2,0.)
    r=add((I,0.),mul(h,p),-1);r0=up(norm(r[0])+r[1]);assert r0<1,'inverse residual not contractive'
    g=up(norm(P)/(1-r0));e0=up(g*r0)
    r=add(mul(h,p1),mul(h1,p));r1=up(norm(r[0])+r[1]);e1=up(g*(r1+(norm(h1[0])+h1[1])*e0))
    r=add(add(mul(h,p2),mul(h1,p1)),mul(h2,p));r2=up(norm(r[0])+r[1]);e2=up(g*(r2+(norm(h1[0])+h1[1])*e1+(norm(h2[0])+h2[1])*e0))
    return (P,e0),(P1,e1),(P2,e2)

def loop(h,h1,h2,b0,b1,b2,c2):
    g,g1,g2=inverse_jet(h,h1,h2)
    t=tr(g,c2)
    # physical mixed Taylor terms, including odd-odd
    terms=[tr(mul(mul(g,a),r),adj(b)) for a,r,b in [(b2,g,b0),(b0,g,b2),(b1,g,b1),(b1,g1,b0),(b0,g1,b1),(b0,g2,b0)]]
    v=t[0].copy();e=t[1];size=float(np.abs(v).max())
    for x,f in terms:
        v-=x;e+=f;size+=float(np.abs(x).max())
    v=v/2+33/64
    return v,up(e/2+eta(8)*(1+size))

def exact_sum(v):return sum((Q(float(x)) for x in v),Q(0))

def run(checkpoint,output,M,batch,max_batches):
    raw=Path(checkpoint).read_bytes();sha=hashlib.sha256(raw).hexdigest()
    assert sha=='bfd4e182f2b923b9b371454cea36f0b988ddffff8e038eac0f0807136bc36eb3','unexpected original source checkpoint'
    data=json.loads(raw);polys=source(data);z=roots(M);path=Path(output)
    s=json.loads(path.read_text()) if path.exists() else {'M':M,'sha':sha,'next':0,'sum':'0','radius':'0','version':1}
    assert s['M']==M and s['sha']==sha and s['version']==1 and 0<=s['next']<=M**4
    total=Q(s['sum']);err=Q(s['radius']);assert err>=0;done=0
    for lo in range(s['next'],M**4,batch):
        hi=min(lo+batch,M**4);idx=np.array(np.unravel_index(np.arange(lo,hi),(M,)*4)).T
        v,e=loop(*(p(idx,z) for p in polys));total+=exact_sum(v);err+=(hi-lo)*Q(e)
        s.update(next=hi,sum=str(total),radius=str(err));tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(s));tmp.replace(path);done+=1
        if max_batches and done>=max_batches:break
    if s['next']==M**4:
        lo=(total-err)/M**4;hi=(total+err)/M**4
        print('exact grid interval',lo,hi,float(lo),float(hi),flush=True)
        if M==2:
            assert lo<=-Q(1486855541,10160640000)<=hi,'exact M2 replay failed'
        if M==48:
            # The source-pinned exact winding receipt gives a bound < 0.003573.
            w=Q(3573,10**6);print('CT enclosure',lo-w,hi+w,'pure bracket negative',hi+w<-Q(25,128),flush=True)
    else:print('checkpoint',s['next'],'/',M**4,flush=True)

def selftest():
    # Noncommuting exact 2x2 physical jets, independent exact sympy comparator.
    import sympy as S
    J=S.I
    H=S.Matrix([[3,1+J],[1-J,4]]);H1=S.Matrix([[1,J],[-J,0]]);H2=S.Matrix([[0,1],[1,1]])
    B=[S.Matrix([[1,J],[2,1]]),S.Matrix([[J,2],[0,1]]),S.Matrix([[1,1],[J,0]])];C=S.Matrix([[2,J],[-J,-1]])
    def ball(m):return np.array(m.tolist(),dtype=complex)[None,:,:],0.
    g=H.inv();g1=-g*H1*g;g2=g*H1*g*H1*g-g*H2*g
    terms=[S.trace(g*a*r*b.conjugate().T) for a,r,b in [(B[2],g,B[0]),(B[0],g,B[2]),(B[1],g,B[1]),(B[1],g1,B[0]),(B[0],g1,B[1]),(B[0],g2,B[0])]]
    exact=S.re((S.trace(g*C)-sum(terms))/2)+S.Rational(33,64)
    v,e=loop(*map(ball,[H,H1,H2,*B,C]));assert abs(Q(float(v[0]))-Q(exact))<=Q(e)
    for M in (2,4,48):
        z=roots(M);assert all(abs(x)<=1+2**-50 for x in z)
        assert abs(z[0]-1)<=2**-50
        if M%4==0:assert abs(z[M//4]-1j)<=2**-50
    print('PASS noncommuting exact comparator and root controls',exact,float(v[0]),e)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('checkpoint',nargs='?');p.add_argument('output',nargs='?');p.add_argument('--M',type=int,default=48);p.add_argument('--batch',type=int,default=64);p.add_argument('--max-batches',type=int,default=0);p.add_argument('--selftest',action='store_true');a=p.parse_args()
    if a.selftest:selftest()
    else:assert a.M>0 and a.batch>0 and a.max_batches>=0;run(a.checkpoint,a.output,a.M,a.batch,a.max_batches)
