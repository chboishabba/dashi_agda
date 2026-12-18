"""TG117. Exact Laurent circle controls, spectral padding and symbolic Ward checks."""
from fractions import Fraction as Q
from sympy import symbols, expand, diff, Function, simplify
from itertools import product

count = 0
def check(ok):
    global count
    assert ok
    count += 1

x,y = symbols('x y')
l,m = [Function(f)(x,y) for f in ('l','m')]
from sympy import exp
A = exp(l)*m
a,b = diff(l,x),diff(l,y)
check(simplify(diff(A,x,y)-b*diff(A,x)-a*diff(A,y)
               +(a*b-diff(l,x,y))*A-exp(l)*diff(m,x,y)) == 0)
# Pointwise divergence certificates before integrating Haar.
check(simplify(exp(2*l)*(m*diff(m,x,y)-m**2*a*b)+diff(A,x)*diff(A,y)
               -(diff(exp(2*l)*m*diff(m,y),x)+diff(exp(2*l)*m*diff(m,x),y))/2) == 0)
check(simplify(2*A**2*diff(l,x,x)+4*A*a*diff(A,x)-2*diff(A**2*a,x)) == 0)
T = Function("T")(x,y)
flux = (diff(exp(2*l)*m*diff(m,y),x)+diff(exp(2*l)*m*diff(m,x),y))/2
contact = A**2*(diff(T,x,y)+b*diff(T,x)+a*diff(T,y))/2
current = (diff(T*exp(2*l)*m*diff(m,y)-A**2*diff(T,y)/2,x)+diff(T*exp(2*l)*m*diff(m,x)-A**2*diff(T,x)/2,y))/2
check(simplify(T*flux-contact-current)==0)
print('symbolic checkpoint', count, flush=True)

# Circle K(x,z)=1+2t cos(x-z); exact Fourier eigenvalues 1,t,t.
# Integrate MR7 with nonconstant W via A=Wm, all Laurent polynomials.
def mul(f,g):
    out={}
    for (i,j),v in f.items():
        for (k,h),w in g.items():
            p=i+k,j+h
            out[p]=out.get(p,0)+v*w
    return out
def D(f,r):
    return {k:k[r]*v for k,v in f.items()}  # omit common imaginary unit
def av(*fs):
    p={(0,0):Q(1)}
    for f in fs:
        p=mul(p,f)
    return p.get((0,0),0)

for t in (Q(1,8),Q(1,4),Q(2,5)):
    c=2*t/(1-2*t)+(2*t/(1-2*t))**2
    for n in range(1,7):
        W={(0,0):1,(1,-1):t**n,(-1,1):t**n}
        for h in range(-3,4):
            M={(1,0):1,(-1,0):1,(0,1):h,(0,-1):h,(1,-1):2,(-1,1):2}
            F=mul(W,M)
            check(av(W,W,M,D(D(M,0),1))-av(M,M,D(W,0),D(W,1))
                  == -av(D(F,0),D(F,1)))
            # Signed band-limited B; K B K eigenweights. Opposite
            # frequencies paired to produce a real kernel.
            B={(i,j):Q(h+i*j+i*i-j*j,3) for i,j in product(range(-1,2),repeat=2)}
            def norm(r,s,dx=0,dy=0):
                return sum(v*v*t**(2*(abs(i)*r+abs(j)*s))*i**(2*dx)*j**(2*dy)
                           for (i,j),v in B.items())
            r,s=n,n+2
            N=norm(r,s)
            check(norm(r,s,1)<=c*norm(r-1,s))
            check(norm(r,s,1,1)<=c*c*norm(r-1,s-1))
            check(norm(r-1,s-1)**n<=norm(0,0)*N**(n-1))
            check(norm(r-1,s-1)>=max(norm(r-1,s),norm(r,s-1))>=N)
print('circle checkpoint', count, flush=True)
for n in (3,5,10,20,50,100):
    z=Q(n*n-1,n*n)
    b=2*n
    # Two off-diagonal spectral entries of the multiplication.
    E=2*z**(2*n)*(1-z**b)**4
    V=2*z**(2*n+b)*(1-z**b)**2
    check(E/V==(1-z**b)**2/z**b)
    check(E/V<=Q(4,n*n)/(1-Q(2,n)))
print(count, 'exact controls PASS')
