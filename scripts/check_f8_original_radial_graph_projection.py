"""Original F8 bump: continuum smoothness, exact FV centre obstruction,
and graph-compatible comparison lift. No change to the native source.
All radial calculations here use u=r/eps (physical A scales eps^-2).
"""
from fractions import Fraction as F
from functools import lru_cache
import math
import numpy as np
import sympy as s
from scipy.linalg import solve_banded

DIMS=(3,7,11)


def coeff(d,j):
    hi=F(2*j+1,2);lo=max(F(0),F(2*j-1,2));den=hi**d-lo**d
    return d*hi**(d-1)/den,d*lo**(d-1)/den


def avg2(d,j):
    hi=F(2*j+1,2);lo=max(F(0),F(2*j-1,2))
    return F(d,d+2)*(hi**(d+2)-lo**(d+2))/(hi**d-lo**d)


def local_laplacian(d,v):
    out=[]
    for j in range(len(v)-1):
        cp,cm=coeff(d,j)
        out.append(cp*(v[j+1]-v[j])+(cm*(v[j-1]-v[j]) if j else 0))
    return out


y=s.Symbol('y',positive=True)
D=lambda p:s.expand(y*y*(s.diff(p,y)-p))

@lru_cache(None)
def original(d,k):
    # x=u²; y=1/(1-x). F(x)=exp(1-y). D is exp-conjugated d/dx.
    fs=[s.Integer(1)]
    for _ in range(4):fs.append(D(fs[-1]))
    x=1-1/y
    p={3:s.Rational(32,5)*x*x*fs[4]+32*x*fs[3]+24*fs[2],
       7:s.Rational(64,7)*x*fs[4]+32*fs[3],
       11:s.Rational(16,35)*fs[4]}[d]
    for _ in range(k):p=s.expand(-4*x*D(D(p))-2*d*D(p))
    return s.Poly(s.expand(p),y)


def check_exact():
    u=s.Symbol('u',positive=True);f=s.Function('F');b=f(u*u)
    prim=[s.Rational(2,5)*(u*u*s.diff(b,u,3)+2*u*s.diff(b,u,2)-2*s.diff(b,u)),
          s.Rational(4,7)*(u**4*s.diff(b,u,3)-3*u**3*s.diff(b,u,2)+3*u**2*s.diff(b,u)),
          (u**6*s.diff(b,u,3)-12*u**5*s.diff(b,u,2)+75*u**4*s.diff(b,u)-315*u**3*b)/35]
    fs=[s.Integer(1)]
    for _ in range(4):fs.append(D(fs[-1]))
    for d,p in zip(DIMS,prim):
        target=(s.diff(p,u)+(27*u*u*b if d==11 else 0))/u**(d-1)
        actual=s.simplify(target.replace(lambda a:a.func==f,lambda a:s.exp(1-1/(1-a.args[0]))).doit())
        expect=s.exp(1-1/(1-u*u))*original(d,0).as_expr().subs(y,1/(1-u*u))
        assert s.simplify(actual-expect)==0
        P=original(d,0).as_expr();linear=s.expand(s.diff(P,y)-P).subs(y,1)
        assert linear=={3:-56,7:s.Rational(288,7),11:s.Rational(304,35)}[d]
        m=(d+1)//4+1
        v=[avg2(d,j) for j in range(m+1)]
        for _ in range(m):v=local_laplacian(d,v)
        assert v[0]!=0 and F(d,2)+2-2*m==F(-1,2)
        # Nodal r² has exact Laplacian, so the centre mismatch is specific
        # to the projection, not the continuum source.
        assert local_laplacian(d,[F(j*j) for j in range(m+1)])==[2*d]*m
        # Every graph iterate is polynomial(y)*exp(1-y). Bound each by
        # 3 sum |c_j| j! on y>=1, using exp(y)>=y^j/j! and e<3.
        cap=sum(3*abs(c)*math.factorial(j[0]) for j,c in original(d,m).terms())
        assert cap>0
        print('PASS d',d,'power',m,'source r² coefficient',linear,'FV centre residue',v[0], 'weighted exponent -1/2',flush=True)


def sample(d,k,u):
    u=np.asarray(u);out=np.zeros_like(u,dtype=float);mask=(u<1)&(u>=0)
    Y=1/(1-u[mask]**2)
    # Avoid overflow times underflow at support; exact function is flat.
    good=Y<600
    poly=original(d,k);coef=np.array([float(poly.nth(i)) for i in range(poly.degree()+1)])
    vals=np.zeros_like(Y);vals[good]=np.polynomial.polynomial.polyval(Y[good],coef)*np.exp(1-Y[good]);out[mask]=vals
    return out


def graph_chart(d,n,m):
    # Outer ghost at u=2; exact compact support is u<=1.
    h=2/n;u=np.arange(n)*h
    cp,cm=np.array([list(map(float,coeff(d,j))) for j in range(n)]).T/h**2
    band=np.zeros((3,n));band[1]=cp+cm;band[0,1:]=-cp[:-1];band[2,:-1]=-cm[1:]
    def apply(v):
        out=(cp+cm)*v;out[:-1]-=cp[:-1]*v[1:];out[1:]-=cm[1:]*v[:-1];return out
    # Exact maximum-principle inverse bound from ghost-zero quadratic barrier.
    b=(4-u*u)/(2*d)
    assert np.max(abs(apply(b)-1))<1e-9
    chain=[sample(d,m,u)]
    for _ in range(m):chain.append(solve_banded((1,1),band,chain[-1]))
    err=max(np.max(abs(apply(chain[i+1])-chain[i]))/max(1,np.max(abs(chain[i]))) for i in range(m))
    assert np.isfinite(chain[-1]).all() and err<1e-5
    V=(((u+h/2)**d-np.maximum(u-h/2,0)**d)/d)
    norm=lambda z:float(np.sqrt(V@(z*z)))
    return norm(chain[-1]-sample(d,0,u)),norm(chain[0]),err


def main():
    check_exact()
    for d in DIMS:
        # Compare the graph lift of the literal source, not a smoother fixture.
        m=(d+1)//4+1
        rows=[graph_chart(d,n,m) for n in (64,128,256)]
        print('graph comparison d',d,'weighted difference, top graph norm, chain residual',rows,flush=True)
    print('OPEN original FV source residual in receiver estimate, time discretization and native same-clock acceptance',flush=True)

if __name__=='__main__':main()
