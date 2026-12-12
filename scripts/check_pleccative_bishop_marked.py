"""JMD/DASHI independent exact symbolic and rational controls.
Not an Agda/Lean elaboration or physical GPU receipt.
"""
from fractions import Fraction as Q
from itertools import product
import sympy as S
from check_pleccative_hopf_diagonal import Z,O,W,V,RAYS,add,sub,mul,bar,scale,coarse,opposite


def symbolic():
    a,b,c,d,e,f,g,h,p,q,k,l=S.symbols('a b c d e f g h p q k l',real=True)
    x=a+S.I*b; y=c+S.I*d; z=e+S.I*f; t=g+S.I*h; u=p+S.I*q; v=k+S.I*l
    C=S.conjugate
    N=lambda x:S.expand(x*C(x))
    n=N(x)+N(y); m=N(z)+N(t); r=C(x)*z+C(y)*t
    tests=[C(x*C(y))-y*C(x),
           x*r-N(x)*z-x*C(y)*t,
           y*r-y*C(x)*z-N(y)*t,
           N(z)*z+z*C(t)*t-m*z,
           t*C(z)*z+N(t)*t-m*t,
           N(x*u)+N(y*u)-n*N(u),
           C(x)*(x*u)+C(y)*(y*u)-n*u,
           N(x*u)-N(y*u)-(N(x)-N(y))*N(u),
           x*u*C(y*u)-N(u)*x*C(y),
           N(z-x*r)+N(t-y*r)-(m+(n-2)*N(r)),
           N(z-x*v)+N(t-y*v)-(m-2*S.re(C(v)*r)+n*N(v)),
           N(2*x*C(y)-2*z*C(t))+(N(x)-N(y)-N(z)+N(t))**2-(n*n+m*m-4*N(r)+2*n*m),
           N(r)+N(x*t-y*z)-n*m]
    for i,expr in enumerate(tests):
        assert S.expand(expr)==0,(i,S.expand(expr))
    # Actual Bishop chart from/to, with the square-root relation.
    s=S.Symbol('s',real=True)
    xx=a-b/2; yy=s*b/2
    assert S.expand(xx+s*yy/3-a)==b*(s*s-3)/6 or S.expand(xx+s*yy/3-a-b*(s*s-3)/6)==0
    assert S.expand(2*s*yy/3-b-b*(s*s-3)/3)==0
    print(f'PASS {len(tests)} symbolic Cartesian Gram/metric identities; two inverse-chart reductions')


def total(values):
    out=Z
    for v in values:out=add(out,v)
    return out


def dft(row,inv=False):
    sign=1 if inv else -1
    return tuple(scale(total(mul(RAYS[(sign*k*j)%3],row[j]) for j in range(3)), Q(1,3) if inv else Q(1)) for k in range(3))


def direct(data,n,inv=False):
    inds=list(product(range(3),repeat=n));sign=1 if inv else -1
    return {k:scale(total(mul(RAYS[(sign*sum(a*b for a,b in zip(k,j)))%3],data[j]) for j in inds),Q(1,3**n) if inv else Q(1)) for k in inds}


def axis_transform(data,n,axis,inv=False):
    out={}
    for rest in product(range(3),repeat=n-1):
        idx=lambda k:rest[:axis]+(k,)+rest[axis:]
        row=dft(tuple(data[idx(k)] for k in range(3)),inv)
        out.update({idx(k):v for k,v in enumerate(row)})
    return out


def tensor(data,n,inv=False):
    order=range(n) if inv else reversed(range(n))
    for ax in order:data=axis_transform(data,n,ax,inv)
    return data


def encode(x):return coarse(x),opposite(x)
def decode(p):return sub(*p)


def main():
    symbolic()
    fields=[tuple((Q((i*7+j*11)%13-6,5),Q((i*3-j*5)%11-5,7)) for i in range(3)) for j in range(12)]
    for f,a,sgn in product(fields,range(3),(1,-1)):
        F=dft(f);p=mul(RAYS[a],F[2 if sgn==1 else 1]);q=mul(RAYS[-a%3],F[1 if sgn==1 else 2])
        p,q=decode(encode(p)),decode(encode(q))
        unmarked=(F[0],mul(RAYS[a],q),mul(RAYS[-a%3],p)) if sgn==1 else (F[0],mul(RAYS[-a%3],p),mul(RAYS[a],q))
        assert dft(unmarked,True)==f
    units=RAYS+tuple(scale(r,-1) for r in RAYS)
    for i,j,x in product(units,units,[v for f in fields for v in f]):
        assert decode(encode(mul(mul(i,decode(encode(x))),bar(j))))==mul(mul(i,x),bar(j))
    inds=list(product(range(3),repeat=4))
    for k in inds:
        f={i:O if i==k else Z for i in inds};F=tensor(f,4)
        assert all(F[i]==RAYS[-sum(a*b for a,b in zip(i,k))%3] for i in inds)
        assert tensor({i:decode(encode(v)) for i,v in F.items()},4,True)==f
    for seed in range(4):
        f={i:(Q((j*7+seed*11)%41-20,7),Q((j*13-seed*3)%37-18,11)) for j,i in enumerate(inds)}
        F=tensor(f,4);assert F==direct(f,4)
        assert tensor({i:decode(encode(v)) for i,v in F.items()},4,True)==f
    print('PASS 72 actual marked inverse controls; 1296 six-unit gauge controls; 81 basis and 4 dense four-axis DFT/readback controls')


if __name__=='__main__':main()
