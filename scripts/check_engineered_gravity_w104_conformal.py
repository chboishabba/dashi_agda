"""W104: exact conformal wall transport and fixed-filter diagnostic/visual proof.
The Fourier fixtures test algebra and commutator scaling, not the curved IBVP.
"""
import argparse,hashlib,json
from pathlib import Path
import numpy as np
import sympy as S
from check_engineered_gravity_w103_signed_cone_energy import columns, weight


def exact():
    t,k,K,w=S.symbols('t k K w',positive=True)
    tau=S.symbols('tau',real=True)
    m=S.Function('m')(tau);p=S.Function('p')(tau)
    # t = exp(tau); original coordinate derivative is exp(-tau)*d/dtau.
    dt=lambda f:S.exp(-tau)*S.diff(f,tau)
    assert S.simplify(S.exp(2*tau)*dt(dt(m))-(S.diff(m,tau,2)-S.diff(m,tau)))==0
    assert S.simplify(S.exp(2*tau)*dt(S.exp(-tau)*p)-(S.diff(p,tau)-p))==0
    B,C,D,E=columns(K,w);B0,C0,D0,E0=columns(1,1)
    A=S.diag(K,w);assert B==B0*A and C==C0*A and D==D0 and E==E0
    # Full scalar original stress/material, retain background terms after transport.
    l,j,x,zz,u,v,U,V,L,J,X=S.symbols('l j x zz u v U V L J X')
    b=1/t;beta=S.sqrt(1+b*b);Kt=S.symbols('Kt',real=True)
    dr=w*(S.I*k*v/t-j/(2*t))+K*(U/t+l/(2*t))-3*b*K*u
    dp=w*(S.I*k*v/t-j/(2*t))/3+K*(U/t+l/(2*t))+(Kt+3*b*K)*u
    assert S.expand(t*dr-(w*(S.I*k*v-j/2)+K*(U+l/2)-3*K*u))==0
    assert S.expand(t*dp-(w*(S.I*k*v-j/2)/3+K*(U+l/2)+(t*Kt+3*K)*u))==0
    # Pbar=t*p, its time jet is (L,J,X); u_tau=U,v_tau=V.
    au=-(3*b+Kt/K)*U/t-(k*k/t**2+3*b*b)*u-(L-l+J-j)/(2*t*t)+S.I*k*x/t**2-(3*b+Kt/(2*K))*l/t
    av=(X-x)/t**2+b*V/t-b*b*v+S.I*k/t*(S.I*k*v/(3*t)-j/(6*t)-l/(2*t))
    ru=-((2+t*Kt/K)*U+3*u)+(l+j)/2-(3+t*Kt/(2*K))*l
    rv=2*V-v-x
    assert S.expand(t*t*au+U+k*k*u-(-(L+J)/2+S.I*k*x+ru))==0
    assert S.expand(t*t*av+V+k*k*v/3-(X-S.I*k*(j/6+l/2)+rv))==0
    # The time-only weight is scalar 1/(Jwall*a_j) after coefficient reopening.
    Jw,a=S.symbols('Jw a',positive=True)
    assert S.cancel(Jw/(Jw*a)*a)==1
    r=S.symbols('r',real=True)
    for i in (0,1):
        b0=(r*B0+C0)[:,i];d=(r*D+E)[i,:].T
        H=weight(b0,d);assert (H*b0-d).applyfunc(S.cancel)==S.zeros(6,1)
    return 9


def filters(x):
    # C-infinity step; zero and one are exact outside the transition.
    def step(y):
        a=np.exp(-1/np.maximum(y,1e-12));b=np.exp(-1/np.maximum(1-y,1e-12))
        out=np.divide(a,a+b,out=np.zeros_like(a),where=(a+b)>0)
        return np.where(y<=0,0,np.where(y>=1,1,out))
    angles=[np.pi/2*step((np.abs(x*x-s)-1/24)/(1/12-1/24)) for s in (1,1/3)]
    cu,cv=map(np.cos,angles);cu=np.where(np.abs(x*x-1)>=1/12,0,cu);cv=np.where(np.abs(x*x-1/3)>=1/12,0,cv)
    c0=np.where(np.abs(x*x-1)<1/12,np.sin(angles[0]),np.where(np.abs(x*x-1/3)<1/12,np.sin(angles[1]),1))
    return np.array([cu,cv,c0])


def diagnostics():
    rows=[]
    for k in (32,64,128,256,512,1024,2048,4096):
        gamma=k/8;om=np.arange(-3*k,3*k+1,dtype=float);lam=np.sqrt(gamma**2+k*k+om*om)
        f=filters(om/k);assert np.max(np.abs(np.sum(f*f,axis=0)-1))<1e-14
        # Exact Fourier matrix of [chi(D/k), exp(i*tau)] is a weighted shift.
        diff=filters((om+1)/k)-f;out=np.sqrt(gamma**2+k*k+(om+1)**2)
        a=float(np.max(np.abs(diff)));b=float(np.max(np.abs(diff)*np.sqrt(out)))
        c=float(np.max(np.abs(diff)*np.sqrt(out)*np.abs(gamma+1j*om)/lam))
        rows.append((k,a,b,c))
    # The narrow bands need not exhibit asymptotic decrease at small k.
    assert .45<rows[-1][1]/rows[-2][1]<.55
    assert .65<rows[-1][2]/rows[-2][2]<.77
    assert .65<rows[-1][3]/rows[-2][3]<.77
    return rows


def owner_replay(path,extracted=False):
    raw=path.read_bytes()
    if not extracted:
        assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='02de72db39ea27abb598d0f586399f9d1ce3e839'
        raw=raw[raw.index(b'def material('):raw.index(b'def coefficients(')]
    assert hashlib.sha256(raw).hexdigest()=='a9247815595e7de537d573db171934d8b16dbf0e44816c9f8962921ca6f6e16b'
    eta=np.diag([-1.,1.,1.,1.,1.]);ns=dict(np=np,E=eta,I4=np.eye(4));exec(compile(raw,str(path),'exec'),ns)
    rng=np.random.default_rng(104);count=0;err=0.
    ids=((0,0),(1,1),(2,2),(3,3),(4,4),(0,3))
    def pack(h):return np.array([h[i,j] for i,j in ids])
    def rand(shape):return rng.normal(size=shape)+1j*rng.normal(size=shape)
    def metric():
        a=rand(5);h=np.diag([a[0],a[1],a[1],a[2],a[3]]);h[0,3]=h[3,0]=a[4];return h
    for t in (1.,1.025,1.05):
        b=1/t;beta=np.sqrt(1+b*b);w=b**4/12;K=b*b/(3*beta)-w;Kt=-b**3*(2+b*b)/(3*beta**3)+4*b*w
        B,C,D,E=map(lambda a:np.asarray(a,float),columns(K,w));K0=np.diag([-1/beta,-beta,-beta,-beta]);eta4=eta[:4,:4]
        for k in (0,1,32,4096):
            for _ in range(4):
                p,pt=metric(),metric();m,mt=rand(2),rand(2);u,v=m;U,V=mt;Csrc=rand((4,4));R=rand(4);R[1:3]=0
                mm=np.array([u,0,0,v]);mv=np.array([U,0,0,V]);dn,acc,T,skew=ns['boundary'](t,k,p/t,(pt-p)/t**2,mm,mv/t,Csrc,R)
                l,j,x,zz=p[0,0],np.trace(p[1:4,1:4]),p[0,3],p[4,4]
                dr=-w*j/2+K*l/2-3*K*u;dp=-w*j/6+K*l/2+(t*Kt+3*K)*u
                T0=np.diag([-dr,dp,dp,dp]);T0[0,3]=w*(x+v);T0[3,0]=K*x-w*v
                h=p[:4,:4];g=2*eta4@(-3*T0+np.trace(T0)*np.eye(4)+t*Csrc)+h@K0-K0@h+zz*eta4@K0
                lower=np.zeros((5,5),complex);lower[:4,:4]=(g+g.T)/2;lower[4,4]=np.trace(eta4@lower[:4,:4])-2*np.trace(K0)*zz+2*np.trace(K0@eta4@h)
                exp=pack(lower)+B@mt+1j*k*C@m
                rr=np.array([-(2+t*Kt/K)*U-3*u+(l+j)/2-(3+t*Kt/(2*K))*l,2*V-v-x])+t*t*np.array([R[0]/K,R[3]/w])
                mat=-k*k*np.array([1,1/3])*m+D@pack(pt)+1j*k*E@pack(p)+rr
                np.testing.assert_allclose(t*pack(dn),exp,rtol=2e-12,atol=2e-10)
                np.testing.assert_allclose(t*t*acc[[0,3]]+mt,mat,rtol=2e-12,atol=2e-8)
                np.testing.assert_allclose(t*skew[:4,:4],(g-g.T)/2,rtol=2e-12,atol=2e-10)
                err=max(err,float(np.max(np.abs(t*pack(dn)-exp))),float(np.max(np.abs(t*t*acc[[0,3]]+mt-mat))))
                count+=1
    return count,err


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--receipt',type=Path,required=True);ap.add_argument('--owner-slice',type=Path);ap.add_argument('--output',type=Path);a=ap.parse_args()
    checks=exact();rows=diagnostics();count,err=owner_replay(a.owner_slice or Path(__file__).with_name('check_f8_original_retarded_all_sector.py'),a.owner_slice is not None)
    out=dict(grouped_symbolic_controls=checks,owner_fixtures=count,owner_max_absolute_error=err,extracted_owner=a.owner_slice is not None,filter_shift_rows=rows,scope='owner wall rechart and periodic multiplier diagnostics; not a coupled evolution or analytic certificate')
    a.receipt.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)
    if a.output:
        a.output.mkdir(parents=True,exist_ok=True)
        np.savetxt(a.output/'filter_shift.csv',rows,delimiter=',',header='k,L2,Hhalf,normalized_derivative_Hhalf',comments='')

if __name__=='__main__':main()
