"""Direct large-range BMOR scalar check, using the middle certificate's
interval arithmetic and finite zeta/trapezoid primitives. No BMOR
Section 6.1 individual numerical majorants assumed. Conditional on
analytical inputs (6.1), Prop 5.13, Lemmas 5.14/15, Gamma bounds.
"""
from check_grh_bmor_middle_iv import iv,V,pi,Q,box,acos,logz,cosR

C0=V(149)/140
SLOPE=V('0.22737')
H=V(7)/19

def parts(h):
    # h=1/(ell+1), well-defined at h=0.
    e=18*h/(9+h);c=1+391*h/(74+609*h);r=C0+769*h/(30+482*h)
    A=c-V(1)/2;B=iv.ln(r/A)
    th=lambda a:acos((a-c)/r)
    t=th(1+e);u=th(-e);w=th(1-c)
    k1=(u-t)*(1+e-c)/2-(pi-u)*A+r*(iv.sin(u)+iv.sin(t))/2
    return e,c,r,A,B,t,u,w,k1

def terms(h):
    e,c,r,A,B,t,u,w,k1=parts(h)
    sig=c+A*A/r;d=A-A*A/r
    k2=pi/256*(logz(c+r)+2*sum(logz(c+r*z) for z in cosR))
    k3=(pi-w)/48*(logz(1-c+r)+2*sum(logz(1-c-r*iv.cos(pi*j/24+(1-V(j)/24)*w)) for j in range(1,24)))
    def P(j,a,b,t):
        aa=-4+V(7)/19*((j+c)**2+r*r+4);bb=V(14)/19*r*(j+c);cc=V(10)/19*r
        return a*aa*t+(a*bb+b*aa)*iv.sin(t)-a*cc*iv.cos(t)+b*bb*(t/2+iv.sin(2*t)/4)+b*cc*iv.sin(t)**2/2
    def I(j,a,b,lo,hi):return (P(j,a,b,hi)-P(j,a,b,lo))/4
    K=(I(1,1+e-c,-r,t,u)+I(1,1-2*c,-2*r,u,pi))/(pi*B)
    g=V(1)/1024
    gam=[]
    for a in (0,1):
        gam.append(V(2-a)/50*H/(1-2*H)+((640+216*a)*d-112-39*a)/1536*H/(3+(3*a-7)*H)+g+K*H)
    # Group logarithms before interval evaluation.
    C=(1+((t-pi/2)/2+pi/256+(w-u)/2+(pi-w)/48)/pi)/B
    E=(u-t+w-pi/2)/(2*pi*B)
    R=2/pi*logz(sig)-logz(2*c)/B+(k2+k3)/(pi*B)+max(g.b,*(x.b for x in gam))
    return c,e,k1/(pi*B),C,E,R

def margin(l):
    h=1/(1+l)
    c,e,S,C,E,R=terms(h)
    return (SLOPE-S)*l+2*iv.ln(1+l)-V('0.5')-C*logz(c)-E*logz(1+e)-R

def tail(L):
    h=box(Q(0),1/(1+L))
    e,c,r,A,B,t,u,w,k1=parts(h)
    ep=162/(9+h)**2;cp=391*74/(74+609*h)**2;rp=769*30/(30+482*h)**2
    k1p=(ep-cp)*(u-t)/2-cp*(pi-u)+rp*(iv.sin(u)+iv.sin(t))/2
    Bp=rp/r-cp/A
    Sp=(k1p*B-k1*Bp)/(pi*B**2)
    *_,B0,t0,u0,w0,k10=parts(V(0))
    S0=k10/(pi*B0)
    assert SLOPE.a>S0.b
    c,e,S,C,E,R=terms(h)
    assert C.a>0 and E.a>0 and (2-C-E).a>0
    # zeta(s)<=1+1/(s-1) by integral test.
    # log zeta(c)<=log(1+ell)+log((74+1000h)/391)
    # log zeta(1+eta)<=log(1+ell)+log((9+19h)/18)
    # log terms multiplied by C,E>0. Bound the whole constant expression
    # using h in compact tail box; both remaining slope and log grow.
    LL=V(L.numerator)/L.denominator
    lower=(SLOPE-S0)*LL+(2-C-E)*iv.ln(1+LL)-V('0.5')-max(V(0),Sp.b)-C*iv.ln((74+1000*h)/391)-E*iv.ln((9+19*h)/18)-R
    return lower

if __name__=='__main__':
    L=Q(10000)
    print('tail margin',tail(L),flush=True)
    assert tail(L).a>0
    stack=[(Q(1351,50),L,0)];leaves=0;depth=0;smallest=None
    while stack:
        a,b,k=stack.pop()
        try: m=margin(box(a,b)).a
        except (AssertionError,ValueError,ZeroDivisionError):m=V(-1)
        if m>0:
            leaves+=1;depth=max(depth,k);smallest=m if smallest is None else min(smallest,m)
            if leaves%100==0:print('progress',leaves,'depth',depth,flush=True)
        else:
            assert k<28,(a,b,m)
            mid=(a+b)/2;stack.extend(((mid,b,k+1),(a,mid,k+1)))
    print('PASS full large scalar envelope',leaves,'cells; max depth',depth,'minimum lower margin',smallest,flush=True)
