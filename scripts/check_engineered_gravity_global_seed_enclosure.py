"""Original G3/G4 seed evaluation, analytic truncation bounds, numerical readouts.
No interval quadrature, native evolution or physical acceptance.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
import numpy as np
import sympy as s
from scipy.integrate import quad
from numpy.polynomial import polynomial as poly


def g3_polynomial(order=112):
    # r=tan(t), u=sin(t)*f(r), u''+[1+cos(t)^4/3]u=0.
    # q=1+(3+4cos(2t)+cos(4t))/24.
    q=[F(0)]*(order+1)
    q[0]=F(4,3)
    for n in range(2,order+1,2):
        q[n]=F((-1)**(n//2)*(4*2**n+4**n),24*factorial(n))
    u=[F(0)]*(order+2);u[1]=F(1)
    for j in range(order):
        u[j+2]=-sum(q[i]*u[j-i] for i in range(j+1))/((j+1)*(j+2))
    # Residual of the exact rational polynomial on [0,8/5].
    a=F(8,5); p=[F(0)]*(len(q)+len(u)-1)
    for i,b in enumerate(q):
        for j,c in enumerate(u):p[i+j]+=b*c
    for j in range(2,len(u)):p[j-2]+=j*(j-1)*u[j]
    assert all(x==0 for x in p[:order])
    tail=sum(abs(c)*a**i for i,c in enumerate(p))
    # cos Taylor through odd degree order+1, with bounded derivative.
    rem=(4*(2*a)**(order+2)+(4*a)**(order+2))/ (24*factorial(order+2))
    residual=tail+rem*sum(abs(c)*a**i for i,c in enumerate(u))
    # max norm of first-order fundamental solution <= exp(4t/3)<21.
    # |u-u_exact|, |u'-u_exact'| <= (8/5)*21*residual.
    err=34*residual
    # f(t)=u/sin(t), |error|<=pi/2*sup |e'| (e(0)=0).
    ferr=2*err
    # exact a>=17/18, approximate a differs by <=ferr.
    assert ferr<F(1,18)
    psierr=F(35,17)*ferr/(F(17,18)-ferr)
    return u,residual,psierr


@lru_cache(None)
def g3_coefficients():
    u,res,err=g3_polynomial()
    return np.array([float(x) for x in u]),res,err


def g3_radial(r):
    c,_,_=g3_coefficients();t=np.arctan(r);a=poly.polyval(np.pi/2,c)
    # Use sin(t)=r/sqrt(1+r²), and evaluate u/t near zero.
    f=poly.polyval(t,c[1:])/np.sinc(t/np.pi)
    dfdt=np.zeros_like(t,dtype=float)
    mask=np.abs(t)>1e-4
    tm=np.where(mask,t,1.)
    dfdt=np.where(mask,(poly.polyval(tm,poly.polyder(c))*np.sin(tm)-poly.polyval(tm,c)*np.cos(tm))/np.sin(tm)**2,
                  2*(c[3]+1/6)*t+4*(c[5]+c[3]/6+7/360)*t**3)
    return f/a,dfdt/(a*(1+r*r))


@lru_cache(None)
def york_radial_functions():
    r=s.symbols('r',positive=True)
    fp=-2*(r-s.atan(r))/r**2;gp=-2*(s.atan(r)-r/(1+r*r))/r**2
    b=(s.diff(fp,r)-fp/r)/r**2;v=-s.diff(fp,r)-fp/r;c=-gp/r
    fs=[s.diff(v,r)+b*r,2*s.diff(b,r)*r*r,2*b*r,s.diff(c,r)*r]
    direct=[s.lambdify(r,s.factor(f),'numpy') for f in fs]
    near=[s.lambdify(r,s.series(f,r,0,16).removeO(),'numpy') for f in fs]
    def read(r):return np.array([f(r) for f in (near if r<.15 else direct)])
    return read


EPS=1/2000
Q=F(1,375000)


def source_modes(r):
    A,B,C,D=york_radial_functions()(r)
    U=2*(A*A+D*D);V=2*A*A+B*B+3*C*C+4*A*B+4*A*C+2*B*C-2*D*D
    return EPS**2*np.array([16/(1+r*r)**4+(U+V/3)/8,V/12])


@lru_cache(maxsize=4096)
def first_newton(r):
    # Exact mathematical first iterate has only l=0,2. This evaluator
    # uses non-validated QUADPACK; contraction error excludes quadrature.
    values=[];derivs=[];errors=[]
    for idx,l in enumerate((0,2)):
        if r==0 and l==2:
            values.append(0.);derivs.append(0.);errors.append(0.);continue
        fun=lambda t:source_modes(t)[idx]
        if r==0:
            v,err=quad(lambda t:t*fun(t),0,np.inf,epsabs=1e-16,epsrel=1e-10)
            values.append(v);derivs.append(0.);errors.append(err);continue
        # scaled inner variable prevents division by r^(l+1) near centre
        I,ei=quad(lambda t:t**(l+2)*fun(r*t),0,1,epsabs=1e-16,epsrel=1e-10)
        O,eo=quad(lambda t:t**(1-l)*fun(t),r,np.inf,epsabs=1e-16,epsrel=1e-10)
        inner=r*r*I;outer=r**l*O
        values.append((inner+outer)/(2*l+1))
        derivs.append((-(l+1)*inner+l*outer)/(r*(2*l+1)))
        errors.append((r*r*ei+r**l*eo)/(2*l+1))
    return np.array(values),np.array(derivs),sum(errors)


def g4_radial(r,mu):
    p,dp,err=first_newton(float(r));L=np.array([1.,(3*mu*mu-1)/2])
    return 1+p@L,dp@L,3*mu*p[1],err


def hopf(X):
    x,y,z=X;r2=X@X;d=1+r2
    H=np.array([2*x*z-2*y,2*x+2*y*z,1-x*x-y*y+z*z])
    return H,d


def g3_seed(X):
    X=np.asarray(X,dtype=float);r=np.linalg.norm(X);p,dp=g3_radial(r)
    H,d=hopf(X);A=H/(2*d*d)
    # div H=6z; H.X=z(1+r²), so div A=z/d².
    divA=X[2]/d**2
    grad=np.zeros(3) if r==0 else dp*X/r
    g=np.zeros((5,5));g[0,0]=-1
    g[1:4,1:4]=p*p*(np.eye(3)+np.outer(A,A));g[1:4,4]=g[4,1:4]=p*p*A;g[4,4]=p*p
    v=np.zeros_like(g);v[0,1:4]=v[1:4,0]=-2*grad/p+A*divA;v[0,4]=v[4,0]=divA
    return g,v


def g4_seed(X):
    X=np.asarray(X,dtype=float);r=np.linalg.norm(X);n=X/r if r else np.zeros(3);mu=n[2]
    p,dp,dm,err=g4_radial(r,mu);ez=np.array([0.,0.,1.]);h=np.cross(ez,n)
    A,B,C,D=york_radial_functions()(r)
    Y=-EPS*(A*(np.outer(n,ez)+np.outer(ez,n))+B*mu*np.outer(n,n)+C*mu*np.eye(3)+D*(np.outer(n,h)+np.outer(h,n)))
    H,d=hopf(X);mag=8*H/d**3;b=EPS*mag/p**4;j=EPS*mag/p**8;rho=.75+b@b
    grad=dp*n+dm*(ez-mu*n)/r if r else np.zeros(3)
    g=np.diag([-1.,p**4,p**4,p**4]);K=Y/p**2+.5*g[1:,1:]
    v=np.zeros_like(g);v[1:,1:]=-2*K;v[0,0]=3.;v[0,1:]=v[1:,0]=-2*grad/p
    U=np.r_[-p**6*rho,p**8*j,EPS*mag]
    # Original BR283/284 conservative storage, not a new primitive law.
    return g,v,U,err


def main():
    u,res,err=g3_polynomial();assert err<F(1,10**15)
    # independent transform calculation
    r=s.symbols('r',positive=True);t=s.atan(r);f=s.Function('u');ff=f(t)*s.sqrt(1+r*r)/r
    q=1+1/(3*(1+r*r)**2)
    expected=(s.Subs(s.diff(f(s.Symbol('t')),s.Symbol('t'),2),s.Symbol('t'),t)+q*f(t))/(r*(1+r*r)**s.Rational(3,2))
    assert s.simplify(s.diff(ff,r,2)+2*s.diff(ff,r)/r+ff/(3*(1+r*r)**4)-expected)==0
    print('PASS G3 exact polynomial residual bound',float(res),'normalized sup truncation',float(err),flush=True)
    f0=F(88,2000**2);g4err=7*Q*Q;graderr=7*Q*(f0+Q)
    assert g4err<F(1,10**10) and graderr<F(1,10**9)
    print('PASS G4 exact first Newton truncation sup',float(g4err),'gradient',float(graderr),'excludes numerical quadrature',flush=True)
    # pointwise source packet tests and independent finite-difference harmonic readout
    worst3=worst4=quaderr=0.
    for X in map(np.array,([0.,0.,0.],[.1,.2,.3],[.5,-.2,.7],[2.,1.,-1.])):
        for seed,dim in ((g3_seed,5),(g4_seed,4)):
            out=seed(X);g,v=out[:2];inv=np.linalg.inv(g);dg=np.zeros((dim,dim,dim));dg[0]=v
            for i in range(3):
                delta=np.eye(3)[i]*1e-5;dg[i+1]=(seed(X+delta)[0]-seed(X-delta)[0])/2e-5
            L=(dg.swapaxes(0,1)+dg.swapaxes(0,2)-dg)/2
            c=np.einsum('ij,aij->a',inv,L)
            if dim==5:worst3=max(worst3,np.max(abs(c)))
            else:
                worst4=max(worst4,np.max(abs(c)));quaderr=max(quaderr,out[3]);assert np.isfinite(out[2]).all()
            assert np.min(np.linalg.eigvalsh(g[1:,1:]))>0 and inv[0,0]<0
    assert worst3<1e-7 and worst4<1e-7
    print('PASS original ABI seed packets: finite-difference harmonic',format(worst3,'.3g'),format(worst4,'.3g'),'quad estimator',format(quaderr,'.3g'),flush=True)
    print('OPEN floating arithmetic/quadrature certification, native evolution and curvature receiver',flush=True)

def export_grid(lane,n,R,path):
    import json,time
    start=time.monotonic()
    if n<3 or R<=0:raise ValueError('invalid grid')
    x=np.linspace(-R,R,n);dim=5 if lane=='G3' else 4
    g=np.empty((n,n,n,dim,dim));v=np.empty_like(g)
    U=np.empty((n,n,n,7)) if lane=='G4' else None
    for i in range(n):
        for j,k in np.ndindex((n,n)):
            out=(g3_seed if lane=='G3' else g4_seed)([x[i],x[j],x[k]])
            g[i,j,k],v[i,j,k]=out[:2]
            if U is not None:U[i,j,k]=out[2]
        elapsed=max(time.monotonic()-start,1e-9)
        rate=(i+1)/elapsed
        print('seed slices',i+1,'/',n,'rate',round(rate,3),'ETA_s',round((n-i-1)/rate,2),flush=True)
    meta=json.dumps(dict(lane=lane,n=n,R=R,dx=2*R/(n-1),time=0.,
        source='W12.1 original global G3 or BR280 G4',
        scope='approximate initial seed; floating evaluation not certified; no evolved state'))
    data=dict(g=g,v=v,x=x,metadata=meta)
    if U is not None:data['U']=U
    np.savez_compressed(path,**data)

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--lane',choices=('G3','G4'))
    p.add_argument('--n',type=int,default=5);p.add_argument('--R',type=float,default=.25)
    p.add_argument('--output');a=p.parse_args()
    if a.lane:
        if not a.output: p.error('--lane requires --output')
        export_grid(a.lane,a.n,a.R,a.output)
    else:main()
