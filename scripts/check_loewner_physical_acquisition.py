#!/usr/bin/env python3
"""Physical quarter-turn acquisition using rational enclosures; JMD/DASHI.
Uses the prior exact radial producer. Analytic hypotheses in roadmap.
"""
from fractions import Fraction as Q
from math import isqrt
from check_loewner_radial_certified import C, ONE, R0, coefficients, eval_poly, tail, inverse


def atan_box(x,n=64):
    s=sum(((-1)**k*x**(2*k+1)/Q(2*k+1) for k in range(n)),Q(0))
    t=s+(-1)**n*x**(2*n+1)/Q(2*n+1)
    return min(s,t),max(s,t)


def pi_box():
    l,u=atan_box(Q(1,5)); v,w=atan_box(Q(1,239))
    return 16*l-4*w,16*u-4*v


def exp_neg_box(x,n=48,bits=120):
    assert x>=0
    j=0
    while x>Q(1,2):
        x/=2; j+=1
    t=Q(1); s=t
    for k in range(1,n+1):
        t=-t*x/k; s+=t
    v=s-t*x/(n+1)
    l,u=min(s,v),max(s,v)
    den=1<<bits
    def down(a): return Q(a*den//1,den)
    def up(a): return -down(-a)
    l,u=down(l),up(u)
    for _ in range(j): l,u=down(l*l),up(u*u)
    return l,u


def rho_box(B,a,n,k):
    lo,hi=pi_box(); fac=B*Q(4*n+k,2)/abs(a)
    return exp_neg_box(hi*fac)[0],exp_neg_box(lo*fac)[1]


def rotate(z,k):
    return (z,C(-z.y,z.x),C(-z.x,-z.y),C(z.y,-z.x))[k%4]


def sqrt3_box(bits=100):
    den=1<<bits; v=isqrt(3*den*den)
    return Q(v,den),Q(v+1,den)


def observe(z):
    lo,hi=sqrt3_box(); s=(lo+hi)/2
    a=z.x+s*z.y/3; b=2*s*z.y/3
    c=(a+abs(a-b)-abs(b))/2; d=(b+abs(a-b)-abs(a))/2
    return C(c-d/2,s*d/2),8*z.upper()*(hi-lo)


def profile(h,z,B,a,n):
    w=eval_poly(h,z); ew=tail(h,z); out=[]
    for k in range(4):
        l,u=rho_box(B,a,n,k); r=(l+u)/2
        assert l>0
        target=rotate(w,k if a>0 else -k).scale(r)
        et=u*ew+(u-l)*w.upper()
        assert target.upper()+et<3*R0/4
        x,e=inverse(h,target,bits=110,steps=30)
        y,ey=observe(x); ey+=4*(e+Q(4,3)*et)
        normalized=y.scale(1/r)
        en=ey/l+y.upper()*(u-l)/(l*l)
        out.append((normalized,en,u))
    return w,ew,out


def main():
    fixtures=[([(ONE,Q(1))],1), ([(ONE,Q(1)),(C(Q(3,5),Q(4,5)),Q(2))],-2)]
    states=[C(Q(1,128)),C(Q(1,256),Q(1,256)),C(Q(-1,128),Q(1,512))]
    count=0; pair_count=0; maxerr=Q(0); maxmodel=Q(0)
    for drivers,a in fixtures:
        B=sum(b for _,b in drivers); h=coefficients(drivers,a,24)
        profiles=[profile(h,z,B,a,2) for z in states]
        for w,ew,p in profiles:
            M=w.upper()+ew
            assert Q(128,9)*p[0][2]*M<=Q(1,1024)
            for _,e,_ in p: assert e<Q(1,10**14); maxerr=max(maxerr,e); count+=1
            # Two opposed actual observations approximate chart coordinate.
            est=p[0][0]-p[2][0]
            bound=Q(256,9)*M*M*(p[0][2]+p[2][2])+p[0][1]+p[2][1]
            assert (est-w).norm2()<=(bound+ew)**2
            maxmodel=max(maxmodel,bound)
        for i,(w,ew,p) in enumerate(profiles):
            for v,ev,q in profiles[:i]:
                # Coordinate lower bound <= Euclidean difference.
                lower=max(max(abs((a-b).x),abs((a-b).y))-e-f for (a,e,_),(b,f,_) in zip(p,q))
                assert lower>0
                pair_count+=1
    print(f'PASS {count} physical normalized observation enclosures; {pair_count} separated pairs')
    print(f'max normalized error <= {float(maxerr):.3e}; max opposed approximation bound <= {float(maxmodel):.3e}')


if __name__=='__main__': main()
