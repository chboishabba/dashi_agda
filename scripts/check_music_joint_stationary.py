"""JMD/DASHI exact tensor Fourier and stationary observation enclosures.
Classical Fourier, Lagrange inversion, interpolation and Loewner prior art."""
from fractions import Fraction as Q
from itertools import product
from math import prod

# Scalar (a+b*omega)+i*(c+d*omega), omega^2=-1-omega.
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def scale(x,r): return tuple(a*r for a in x)
def emul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c-b*d

def mul(x,y):
    p,q=emul(x[:2],y[:2]),emul(x[2:],y[2:])
    r,s=emul(x[:2],y[2:]),emul(x[2:],y[:2])
    return p[0]-q[0],p[1]-q[1],r[0]+s[0],r[1]+s[1]

Z=(0,0,0,0); ONE=(1,0,0,0); W=(0,1,0,0); I=(0,0,1,0)
def power(x,n):
    v=ONE
    for _ in range(n):v=mul(v,x)
    return v

def dft(xs,root,inverse=False):
    n=len(xs)
    return [scale(tuple(sum(mul(x,power(root,((1 if inverse else -1)*k*j)%n))[i] for j,x in enumerate(xs)) for i in range(4)),Q(1,n) if inverse else 1) for k in range(n)]

def tensor(f,inverse=False):
    a=[dft(row,I,inverse) for row in f]
    b=[dft(col,W,inverse) for col in zip(*a)]
    return [list(x) for x in zip(*b)]

def binom(x,k):
    return prod((x-j)/Q(j+1) for j in range(k))
def coeff(m,k):return binom(Q(2*(1+m*k),m),k)/Q(1+m*k)
def ell(x):return x[0]-x[1]
def epow(x,n):
    v=(Q(1),Q(0))
    for _ in range(n):v=emul(v,x)
    return v

def moment(w,m,k):return ell(epow(w,1+m*k))

def polynomial_mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def lagrange(nodes,j):
    p=[Q(1)];den=Q(1)
    for k,x in enumerate(nodes):
        if k!=j:p=polynomial_mul(p,[-x,Q(1)]);den*=nodes[j]-x
    return [x/den for x in p]

def tail(M,m,u,L):
    z=4*M**m*u
    assert 0<=z<1
    return 4*M*z**(L+1)/(1-z)

def estimate(m,M,rs,readings,errors):
    nodes=[r**m for r in rs]
    weights=[lagrange(nodes,j) for j in range(4)]
    centers=[];radii=[]
    for k in range(4):
        a=coeff(m,k)
        centers.append(sum(weights[j][k]*readings[j]/rs[j] for j in range(4))/a)
        radii.append(sum(abs(weights[j][k])*(errors[j]/rs[j]+tail(M,m,nodes[j],3)) for j in range(4))/a)
    return centers,radii

def main():
    for r,s,k in product(range(3),range(4),range(4)):
        f=[[Z for _ in range(4)] for _ in range(3)]
        f[r][s]=tuple(int(j==k) for j in range(4))
        F=tensor(f)
        assert tensor(F,True)==f and tensor(tensor(f,True))==f
        for a,b in product(range(3),range(4)):
            assert F[a][b]==mul(f[r][s],mul(power(W,(-a*r)%3),power(I,(-b*s)%4)))
    # Six independent zero-margin rectangle fields: all axial Fourier entries vanish.
    for r,s in product((1,2),(1,2,3)):
        f=[[Z for _ in range(4)] for _ in range(3)]
        f[r][s]=f[0][0]=ONE;f[r][0]=f[0][s]=neg(ONE)
        F=tensor(f)
        assert all(F[a][b]==Z for a,b in product(range(3),range(4)) if not a or not b)
        assert tensor(F,True)==f
    rs=[Q(13,256),Q(14,256),Q(15,256),Q(1,16)]
    states=[(Q(1,32),Q(0)),(Q(3,64),Q(1,64)),(Q(5,64),Q(2,64))]
    count=0; strict=0
    for m,w in product((3,6,9,12),states):
        M=sum(map(abs,w));L=8
        # Exact finite expansion of physical readout ell(g(r*w)); true error from tail.
        y=[r*sum(coeff(m,k)*moment(w,m,k)*r**(m*k) for k in range(L+1)) for r in rs]
        for noise in (Q(1,10**200),Q(1,10**6)):
            err=[r*tail(M,m,r**m,L)+noise for r in rs]
            noisy=[v+noise*(-1)**j for j,v in enumerate(y)]
            c,e=estimate(m,M,rs,noisy,err)
            for k in range(4):
                v=moment(w,m,k); assert abs(c[k]-v)<=e[k];count+=1
            if noise<Q(1,10**50):
                assert all(e[k]<max(abs(moment(w,m,k)),M**(1+m*k))/10 for k in range(4));strict+=1
    print('PASS 48 exact tensor basis roundtrips and direct characters; 6 mixed rectangle modes')
    print('PASS',count,'certified stationary moment enclosures;',strict,'low-noise four-moment fixtures')
if __name__=='__main__': main()
