"""BMOR (arXiv:2005.02989v1), middle-range scalar enclosure.
Uses mpmath.iv directed binary interval arithmetic, not a Lean kernel proof.
Conditional on (6.1), circle bounds, and the Gamma estimates.
"""
from mpmath import iv
from fractions import Fraction as Q
iv.dps=25
V=iv.mpf
pi=iv.pi
N=8
logs=[iv.ln(V(n)) for n in range(1,N+1)]

def q(x):
    return V(x.numerator)/x.denominator

def box(a,b):
    return V([q(a).a,q(b).b])

def acos(x):
    x=V([max(x.a,V(-1)),min(x.b,V(1))])
    def point(z):
        return iv.atan2(iv.sqrt(max(V(0),1-z*z)),z)
    return V([point(x.b).a,point(x.a).b])

def logz(s):
    # zeta decreases on s>1. Trapezoid tail error <= (1/8) int f''.
    assert s.a>1,s
    def at(t):
        f=iv.exp(-t*logs[-1]); base=sum(iv.exp(-t*l) for l in logs[:-1])+f/2+N*f/(t-1)
        return base, base+t*f/(8*N)
    return V([iv.ln(at(s.b)[0]).a,iv.ln(at(s.a)[1]).b])

cosR=[iv.cos(pi*j/128) for j in range(1,64)]

def enclosure(l):
    e=18/(10+9*l);c=1+505/(111*l+430);r=V(149)/140+747/(36*l+283)
    A=c-V(1)/2; sig=c+A*A/r;d=A-A*A/r;B=iv.ln(r/A)
    th=lambda a:acos((a-c)/r)
    t=th(1+e);u=th(-e);w=th(1-c);v=th(-V(1)/2)
    def P(j,a,b,t):
        aa=-4+V(7)/19*((j+c)**2+r*r+4);bb=V(14)/19*r*(j+c);cc=V(10)/19*r
        return a*aa*t+(a*bb+b*aa)*iv.sin(t)-a*cc*iv.cos(t)+b*bb*(t/2+iv.sin(2*t)/4)+b*cc*iv.sin(t)**2/2
    def I(j,a,b,lo,hi):return (P(j,a,b,hi)-P(j,a,b,lo))/4
    k1=(u-t)*(1+e-c)/2-(pi-u)*A+r*(iv.sin(u)+iv.sin(t))/2
    k2=pi/256*(logz(c+r)+2*sum(logz(c+r*z) for z in cosR))
    k3=(pi-w)/48*(logz(1-c+r)+2*sum(logz(1-c-r*iv.cos(pi*j/24+(1-V(j)/24)*w)) for j in range(1,24)))
    k4=I(1,1+e-c,-r,t,u);k5=I(1,1-2*c,-2*r,u,v)
    k6=I(2,-1-2*c,-2*r,v,pi)+2*I(0,1,0,v,pi)
    zc=logz(c);ze=logz(1+e)
    base=2/pi*logz(sig)+(zc-logz(2*c))/B+(k1*l+(u-t)*ze+(ze+zc)/2*(t-pi/2)+pi/256*zc+k2+(ze+zc)/2*(w-u)+(pi-w)/48*zc+k3)/(pi*B)
    K=(k4+k5+k6)/(pi*B)
    # h=1/(T+2): both positive Gamma terms convex in h, K*h linear.
    H=V(7)/19;g=V(1)/1024;gam=[]
    for a in (0,1):
        gam.append(V(2-a)/50*H/(1-2*H)+((640+216*a)*d-112-39*a)/1536*H/(3+(3*a-7)*H)+g+K*H)
    return V('0.22737')*l+2*iv.ln(1+l)-V('0.5')-base-max(g.b,*(x.b for x in gam))

if __name__=='__main__':
    stack=[(Q(299,50),Q(28),0)];leaves=0;depth=0;smallest=None
    while stack:
        a,b,k=stack.pop()
        try: margin=enclosure(box(a,b)).a
        except (AssertionError,ValueError,ZeroDivisionError): margin=V(-1)
        if margin>0:
            leaves+=1;depth=max(depth,k);smallest=margin if smallest is None else min(smallest,margin)
            if leaves%100==0:print('progress',leaves,'depth',depth,flush=True)
        else:
            assert k<22,(a,b,margin)
            m=(a+b)/2;stack.extend(((m,b,k+1),(a,m,k+1)))
    print('PASS full middle scalar envelope',leaves,'cells; max depth',depth,'minimum lower margin',smallest,flush=True)
