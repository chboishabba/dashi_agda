"""P.408 scalar observation square and normalized SU2 radial remainder diagnostics."""
from fractions import Fraction as Q
import mpmath as mp

checks = 0

def ck(ok):
    global checks
    assert ok
    checks += 1

def dot(x, y):
    return sum(a*b for a,b in zip(x,y))/3

def mv(A,x):
    return tuple(sum(a*b for a,b in zip(row,x)) for row in A)

def center(x):
    m=sum(x)/3
    return tuple(a-m for a in x)

K=((Q(7,12),Q(1,12),Q(1,3)),(Q(1,12),Q(5,6),Q(1,12)),(Q(1,3),Q(1,12),Q(7,12)))
w=(Q(-1),Q(0),Q(1)); v=(Q(1),Q(-2),Q(1))
y=center((Q(0),Q(1,4),Q(3,4)))
ck(mv(K,w)==tuple(a/4 for a in w))
ck(mv(K,v)==tuple(3*a/4 for a in v))
ck(dot(w,v)==0)
ck(dot(y,v)/dot(v,v)==Q(1,24))
ck(dot(y,w)/dot(w,w)==Q(3,8))
ck(dot(y,y)<=dot(w,w)/4)
for n in range(32):
    dx=tuple(a-b for a,b in zip(w,mv(K,w)))
    dy=tuple(a-b for a,b in zip(y,mv(K,y)))
    for _ in range(n):
        dx=mv(K,dx); dy=mv(K,dy)
    wx=tuple(a-b for a,b in zip(w,mv(K,w)))
    wy=tuple(a-b for a,b in zip(y,mv(K,y)))
    ck(dot(wx,dx)==Q(2,3)*Q(1,4)**n*Q(3,4)**2)
    ck(dot(wy,dy)==Q(1,288)*Q(3,4)**n*Q(1,4)**2+Q(3,32)*Q(1,4)**n*Q(3,4)**2)
    ck(dot(wy,dy)/dot(wx,dx)==Q(9,64)+Q(1,1728)*3**n)
# Gamma moments: cancellation underlying the derivative estimates.
a=Q(3,2); raw=[Q(1)]
for j in range(1,4): raw.append(raw[-1]*(a+j-1))
mu,var=raw[1],raw[2]-raw[1]**2
third=raw[3]-3*raw[1]*raw[2]+2*raw[1]**3
ck(mu==var==Q(3,2)); ck(third==2*var)
print(f'{checks} exact rational assertions PASS')
# Approximate continuous radial integrals; independent Bessel derivative readback.
mp.mp.dps=50

def radial(k):
    k=mp.mpf(k)
    def moment(j):
        cuts=[mp.mpf(0)]+[mp.mpf(c) for c in (1,4,16,64) if c<2*k]+[2*k]
        return mp.quad(lambda z: mp.exp(-z)*z**(mp.mpf(j)+mp.mpf('.5'))*mp.sqrt(max(mp.mpf(0),2-z/k)),cuts)
    z0=moment(0); m1,m2,m3=(moment(j)/z0 for j in (1,2,3))
    vv=m2-m1*m1; cc=m3-3*m1*m2+2*m1**3
    return m1,(m1-vv)/k,(cc-2*vv)/k**2

def F(k): return k*(1-mp.besseli(2,k)/mp.besseli(1,k))

for k in (3,6,12,30,100,300):
    vals=radial(k)
    for j,yj in enumerate(vals): ck(abs(yj-mp.diff(F,mp.mpf(k),j))<mp.mpf('1e-37'))
    ck(abs(k*k*vals[1])<2); ck(abs(k**3*vals[2])<4)
    print('kappa',k,'k^2 Fprime',mp.nstr(k*k*vals[1],9),'k^3 Fsecond',mp.nstr(k**3*vals[2],9))
for beta in (1,2,5,10,50):
    b=mp.mpf(beta); s=1-mp.diff(F,6*b)
    for delta in (mp.mpf('0.1'),b,3*b):
        R=delta+F(6*b-delta)-F(6*b)-s*delta
        ck(abs(R)*b**3/delta**2<1)
print(f'{checks} total assertions PASS (radial diagnostics approximate)')
