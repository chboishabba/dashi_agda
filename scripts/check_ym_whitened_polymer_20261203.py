"""Native Wilson/Haar jets, Gaussian whitening, finite product-factor oracle.
Not an interacting all-sector polymer acceptance test.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial
import numpy as np
import check_ym_averaged_federbush_jets_20261203 as J
import check_ym_residual_colour_20261203 as C

ZERO=(F(0),)*5; ONE=(F(1),)+ZERO[1:]
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,c):return tuple(c*x for x in a)
def mul(a,b):return tuple(sum(a[j]*b[i-j] for j in range(i+1)) for i in range(5))
def exp(a):
    assert a[0]==0
    out=ONE;p=ONE
    for n in range(1,5):
        p=mul(p,a);out=add(out,scale(p,F(1,factorial(n))))
    return out
def log(a):
    assert a[0]==1
    u=add(a,scale(ONE,-1));out=ZERO;p=ONE
    for n in range(1,5):
        p=mul(p,u);out=add(out,scale(p,F((-1)**(n+1),n)))
    return out
def prod(xs):
    a=ONE
    for x in xs:a=mul(a,x)
    return a
def comps(mask,supports):
    remaining={i for i in range(len(supports)) if mask>>i&1};out=[]
    while remaining:
        part={min(remaining)};remaining-=part
        while True:
            more={j for j in remaining if any(supports[j]&supports[i] for i in part)}
            if not more:break
            part|=more;remaining-=more
        out.append(sum(1<<i for i in part))
    return out
def prod_weight(z):
    w=F(1)
    for x in z:w*=F(1,2) if x==0 else F(1,4)
    return w

def product_controls():
    count=0;supports=[{0,1},{1,2},{2,3},{0},{3}];n=len(supports)
    vals=list(product((-1,0,1),repeat=4));ws=[prod_weight(z) for z in vals]
    assert sum(ws)==1;count+=1
    for seed in range(4):
        zeta=[ZERO for _ in range(1<<n)];direct=ZERO;EA2=F(0);EB=F(0)
        for z,w in zip(vals,ws):
            a,b=[],[]
            for k,X in enumerate(supports):
                i,j=min(X),max(X)
                a.append(F((k+seed)%5-2,9)*z[i]*z[j]**2)
                b.append(F((2*k+seed)%7-3,11)*z[i]**2*z[j]**2)
            factors=[exp((F(0),-x,-y,F(0),F(0))) for x,y in zip(a,b)]
            direct=add(direct,scale(prod(factors),w));EA2+=w*sum(a)**2;EB+=w*sum(b)
            fs=[add(x,scale(ONE,-1)) for x in factors]
            for mask in range(1<<n):
                zeta[mask]=add(zeta[mask],scale(prod(fs[i] for i in range(n) if mask>>i&1),w))
        gas=ZERO
        for mask in range(1<<n):
            term=prod(zeta[m] for m in comps(mask,supports))
            assert term==zeta[mask];count+=1
            assert term[1]==term[3]==0;count+=2
            gas=add(gas,term)
        assert direct==gas;count+=1
        ell=scale(log(gas),-1)
        assert ell[1]==ell[3]==0;count+=2
        assert ell[2]==EB-EA2/2;count+=1
        weights=[F(k+1,10000) for k in range(n)];a=F(1,16);lam=F(1,16)
        for i in range(4):
            label=sum(weights[k]/(1-(lam+2*a)*len(X)) for k,X in enumerate(supports) if i in X)
            assert label<=a;count+=1
            pol=F(0)
            for mask in range(1,1<<n):
                if len(comps(mask,supports))!=1:continue
                U=set().union(*(supports[k] for k in range(n) if mask>>k&1))
                if i not in U:continue
                w=F(1)
                for k in range(n):
                    if mask>>k&1:w*=weights[k]
                pol+=w/(1-(lam+a)*len(U))
            assert pol<=a;count+=1
    return count

def native_jet(seed):
    offsets=C.offsets;free=C.free
    vv={e:(F(0),)+tuple(F(((seed+3*e[1]+sum((j+1)*x for j,x in enumerate(e[0]))+k*k)%7)-3,8) for k in (1,2,3)) for e in free}
    V={e:J.exp({(1,0):v}) for e,v in vv.items()}
    def rel(p,i):return V.get((p,i),J.I)
    W=[];piv=0;count=0
    for i in C.axes:
        paths=[]
        for p in offsets:
            q=tuple(1-x if k==i else x for k,x in enumerate(p))
            paths.append((J.pm(rel(p,i),rel(q,i)),J.I) if p[i]==0 else (rel(p,i),rel(q,i)))
        w,_=J.inverse_mean(paths,J.I);W.append(w)
        piv+=J.jacobian_check(paths,w,J.I);count+=1
    def link(x,i):
        p=tuple(a%2 for a in x);v=rel(p,i)
        return J.pm(v,W[i]) if p[i] else v
    action=[F(0)]*5
    for p in offsets:
        for i,j in C.planes:
            face=J.chain(link(p,i),link(C.step(p,i),j),J.inv(link(C.step(p,j),i)),J.inv(link(p,j)))
            assert face.get((0,0))==J.one;count+=1
            for k in range(1,5):action[k]-=face.get((k,0),J.zero)[0]
    q2=F(0)
    for row in C.A:
        v=J.zero
        for (k,r),coef in row.items():v=J.add(v,J.scale(vv[free[k]],F(coef,16)))
        q2+=sum(x*x for x in v)/2
    assert action[1]==0 and action[2]==q2;count+=2
    haar=-sum(sum(x*x for x in v)/3 for v in vv.values())-F(piv)
    return tuple(action),haar,count

def native_controls():
    count=0;odd=[]
    for seed in range(3):
        a,j,n=native_jet(seed);count+=n
        assert a[2]>0;count+=1
        A=a[3];B=a[4]-j
        pair=scale(add(exp((F(0),-A,-B,F(0),F(0))),exp((F(0),A,-B,F(0),F(0)))),F(1,2))
        ell=scale(log(pair),-1)
        assert ell[1]==ell[3]==0 and ell[2]==B-A*A/2;count+=3
        odd.append(A)
    print('native cubic directional coefficients',odd,flush=True)
    return count

def whitening():
    count=0;worst=0.;min_eig=1e9;max_eig=0.;M=3
    kernels=np.zeros((M,M,M,M,45,45),complex)
    for q in product(range(M),repeat=4):
        a=C.sym(C.A,45,2*np.pi*np.array(q)/M)/16;h=a.conj().T@a
        d,u=np.linalg.eigh(h);t=(u*d**-.5)@u.conj().T
        err=np.max(abs(t@h@t-np.eye(45)));worst=max(worst,err)
        assert err<1e-10;count+=1
        assert d.min()>=1/48 and d.max()<=75/2;count+=1
        min_eig=min(min_eig,d.min());max_eig=max(max_eig,d.max());kernels[q]=t
    x=np.fft.ifftn(kernels,axes=(0,1,2,3))
    assert np.max(abs(x.imag))<1e-10;count+=1
    dist=np.array([sum(min(i,M-i) for i in q) for q in product(range(M),repeat=4)])
    row=np.sum(abs(x.reshape(-1,45,45))*np.exp(.05*dist)[:,None,None],axis=(0,2))
    print('NUMERICAL',count,'PASS; whitening residual',worst,'sample weighted row max',row.max(),'eigenvalue range',min_eig,max_eig,flush=True)
    return count

if __name__=='__main__':
    c=product_controls();print('EXACT product-factor and parity',c,'PASS',flush=True)
    n=native_controls();print('EXACT native Wilson/Haar directional controls',n,'PASS',flush=True)
    whitening();print('EXACT TOTAL',c+n,'PASS',flush=True)
