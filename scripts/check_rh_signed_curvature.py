"""Independent scalar and finite-cloud controls for the RH/GRH signed curvature cut.
No claim about actual off-line zeros or a kernel-verified Lean proof.
All rational inequalities are exact; aperture evaluations are 60-digit diagnostics.
"""
from fractions import Fraction as F
from itertools import product
import sympy as sp
import mpmath as mp


def kernel(w,a,y):
    return (w-a)/((w-a)**2+y*y)+(w+a)/((w+a)**2+y*y)


def base(w,y):
    return 2*w/(w*w+y*y)


def check():
    w,a,y=sp.symbols('w a y', real=True)
    den=((w-a)**2+y*y)*((w+a)**2+y*y)
    assert sp.expand(den-(w*w+y*y)**2-a*a*(a*a+2*y*y-2*w*w))==0
    assert sp.cancel(kernel(w,a,y)-base(w,y)-2*w*a*a*(w*w-a*a-3*y*y)/((w*w+y*y)*den))==0
    near=far=proj=0
    for W,A,Y in product([F(1),F(3,2),F(2),F(4),F(8)], [F(i,32) for i in range(-16,17)], [F(i,16) for i in range(-192,193)]):
        k=kernel(W,A,Y); p=base(W,Y)
        assert p<=3*k; proj+=1
        if abs(Y)<=W/4:
            assert k-p>=A*A/(2*W**3); near+=1
        if abs(Y)>=W:
            assert 0<=p-k<=6*W*A*A/Y**4
            for R in [W,(W+abs(Y))/2,abs(Y)]:
                assert R/(2*Y*Y)<=kernel(R,A,Y)
                assert p-k<=3*W/R**3*kernel(R,A,Y)
                far+=1
    # Finite synthetic clouds include negative far, mixed middle, same-ordinate
    # contribution and critical-line atoms. No actual zero observations.
    clouds=[[(F(1,4),F(0),2),(F(-3,8),F(1,8),3),(F(1,2),F(3,4),1),
             (F(1,5),F(2),4),(F(0),F(5),8),(F(-1,3),F(10),2)],
            [(F(0),F(i),1) for i in range(-12,13)],
            [(F(i%9-4,8),F(i,4),1+abs(i)%3) for i in range(-64,65)]]
    cuts=0
    for cloud,W,R in product(clouds,[F(1),F(2),F(4)],[F(4),F(8),F(16),F(32)]):
        total=sum(m*(kernel(W,a,y)-base(W,y)) for a,y,m in cloud)
        C=sum(m*a*a for a,y,m in cloud if abs(y)<=W/4)
        N=sum(m*(kernel(W,a,y)-base(W,y)) for a,y,m in cloud if abs(y)<=W/4)
        M=sum(m*(kernel(W,a,y)-base(W,y)) for a,y,m in cloud if W/4<abs(y)<R)
        T=sum(m*(base(W,y)-kernel(W,a,y)) for a,y,m in cloud if R<=abs(y))
        wide=sum(m*kernel(R,a,y) for a,y,m in cloud)
        assert total==N+M-T
        assert 0<=T<=3*W/R**3*wide
        assert C/(2*W**3)<=N<=total-M+3*W/R**3*wide
        cuts+=1
    # Same finite aperture, explicit quartic budget from existing Taylor bounds.
    mp.mp.dps=60
    conv=lambda x:mp.mpf(x.numerator)/x.denominator
    apertures=0
    for cloud in clouds:
        C=conv(sum((m*a*a for a,y,m in cloud), F(0)))
        B=conv(sum((m*(F(5,96)*a**4+a*a*y*y/4) for a,y,m in cloud),F(0)))
        for j in range(1,31):
            for sign in [-1,1]:
                u=sign*mp.mpf(2)**(-j)
                val=sum(m*2*mp.sinh(conv(a)*u/2)**2*mp.cos(conv(y)*u) for a,y,m in cloud)
                tol=mp.mpf('1e-58')
                assert abs(val-u*u*C/2)<=u**4*B+tol
                assert C<=2*abs(val)/u**2+2*u*u*B+tol/u**2
                if 2*u*u*B<C: assert val>0
                apertures+=1
    # A full-line integral erases the displacement; the finite aperture's
    # Laplace transform retains it. Symbolic primitive checked for each width.
    v=sp.symbols('v', positive=True)
    assert sp.simplify(sp.diff(sp.atan(y/v),y)-v/(v*v+y*y))==0
    # Classical Laplace primitive: integrate each of the two damped
    # widths before subtracting the projected kernel.
    u=sp.symbols('u', real=True)
    H=sp.exp(-v*u)*(-v*sp.cos(y*u)+y*sp.sin(y*u))/(v*v+y*y)
    assert sp.simplify(sp.diff(H,u)-sp.exp(-v*u)*sp.cos(y*u))==0
    laplace=0
    for W,A,Y in [(F(1),F(1,4),F(0)),(F(1),F(1,3),F(1,2)),
                  (F(2),F(1,2),F(1)),(F(3),F(-2,5),F(2))]:
        W,A,Y=map(conv,(W,A,Y))
        val=2*mp.quad(lambda u:mp.exp(-W*u)*2*mp.sinh(A*u/2)**2*mp.cos(Y*u),[0,1,mp.inf])
        assert abs(val-(kernel(W,A,Y)-base(W,Y)))<mp.mpf('1e-45')
        laplace+=1
    print(f'PASS: 4 symbolic identities; {laplace} Laplace quadratures; {proj} projected bounds; {near} near bounds; {far} far absorptions; {cuts} finite signed cuts; {apertures} 60-digit aperture diagnostics')

if __name__=='__main__': check()
