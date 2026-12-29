"""JMD/DASHI exact controls for rank-independent moment fibres and ray guards."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
import sympy as S


def box(x): return (Q(x), Q(x))
def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[1],-a[0]
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    v=[x*y for x in a for y in b]; return min(v),max(v)
def intersects(a,b): return max(a[0],b[0])<=min(a[1],b[1])
def emul(x,y):
    a,b=x;c,d=y
    return sub(mul(a,c),mul(b,d)),sub(add(mul(a,d),mul(b,c)),mul(b,d))
def moments(s,b,m):
    w=(add(s,b),b); z=(box(1),box(0)); out=[]
    for k in range(1,3*m+2):
        z=emul(z,w)
        if (k-1)%m==0:out.append(sub(*z))
    return out

def sqrt_upper(x):
    den=1<<24
    return Q(isqrt(x.numerator*den*den//x.denominator)+1,den)

def moment_boxes(s,b,m):
    u,v=sum(s)/2,sum(b)/2
    e=(s[1]-s[0]+b[1]-b[0])/2
    R=sqrt_upper(u*u+u*v+v*v)+e
    a,c=u+v,v; x,y=Q(1),Q(0); out=[]
    for k in range(1,3*m+2):
        x,y=x*a-y*c,x*c+y*a-y*c
        if (k-1)%m==0:
            radius=2*k*R**(k-1)*e
            out.append((x-y-radius,x-y+radius))
    return out

def candidates(obs,m,depth=11):
    # Scaled folded chart norm <= 1 implies 0<=s,b<=1.
    s=(max(Q(0),obs[0][0]),min(Q(1),obs[0][1]))
    if s[0]>s[1]:return []
    todo=[((Q(0),Q(1)),0)]; kept=[]
    while todo:
        b,d=todo.pop()
        if add(add(mul(s,s),mul(s,b)),mul(b,b))[0]>1:continue
        if not all(intersects(a,c) for a,c in zip(moment_boxes(s,b,m),obs)):continue
        if d==depth:kept.append(b);continue
        mid=sum(b)/2;todo.extend([((b[0],mid),d+1),((mid,b[1]),d+1)])
    return kept


def main():
    count=0; tight=0
    for m,(s,b) in product((3,6,9,12),[(Q(1,2),Q(0)),(Q(1,2),Q(1,8)),(Q(1,4),Q(1,2)),(Q(1,2),Q(1,4096))]):
        actual=moments(box(s),box(b),m)
        e=Q(1,10**20); obs=[(v[0]-e,v[1]+e) for v in actual]
        kept=candidates(obs,m)
        assert any(lo<=b<=hi for lo,hi in kept)
        width=max(hi for lo,hi in kept)-min(lo for lo,hi in kept)
        tight+=int(width<Q(1,64))
        count+=1
    print('PASS',count,'rank-independent folded interval fibres, including near/exact rank one;',tight,'tight below 1/64',flush=True)
    r=S.symbols('r',real=True); omega=-S.Rational(1,2)+S.I*S.sqrt(3)/2
    families=[[(1,1),(-1,2)],[(1,1),(S.I,2),((3+4*S.I)/5,3)],[(1,1),(omega,1),(S.conjugate(omega),1)]]
    guards=0; invariant=0
    for drivers in families:
        for ray in [1,omega,S.conjugate(omega),-1,-omega,-S.conjugate(omega)]:
            cs=[S.simplify(ray*S.conjugate(z)) for z,b in drivers]
            ds=[1-2*S.re(c)*r+r*r for c in cs]
            numerator=S.Poly(S.expand(sum(-2*b*S.im(c)*S.prod(ds[j] for j in range(len(ds)) if i!=j) for i,(c,(z,b)) in enumerate(zip(cs,drivers)))),r,extension=S.sqrt(3))
            assert numerator.is_zero or numerator.degree()<=2*(len(drivers)-1)
            reflected=[(S.simplify(ray**2*S.conjugate(z)),b) for z,b in drivers]
            symmetric=all(any(S.simplify(z-w)==0 and b==c for w,c in drivers) for z,b in reflected)
            assert numerator.is_zero==symmetric
            invariant+=int(symmetric);guards+=1
    print('PASS',guards,'exact ray numerator controls;',invariant,'invariant rays')
    total=0
    for n in (0,1,2):
        # 81 children per prefix, exact normalized polarization.
        for p in range(3**n):
            f=[Q(((17*i+31*p)%43)-21,7) for i in range(81)]
            mu=sum(f)/81; J=sum(x*x for x in f)/81
            ds=[]
            for i in range(1,81):
                g=[Q(int(j==i)-int(j==0)) for j in range(81)]
                mixed=sum((x+y)**2 for x,y in zip(f,g))/81
                d=Q(81,2)*(mixed-J-Q(2,81));ds.append(d)
            anchor=mu-sum(ds)/81
            assert [anchor]+[anchor+d for d in ds]==f
            total+=1
    print('PASS',total,'81-child reference fibre readbacks')
if __name__=='__main__':main()
