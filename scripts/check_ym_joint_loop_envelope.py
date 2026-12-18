#!/usr/bin/env python3
"""Directed analytic envelope for the actual L=4 regular one-loop integrand.
All scalar majorants use Fraction; sample evaluation errors are NOT certified.
Uses the actual lifted chart Laurent rows and standard SU2 BCH/Wilson jets.
"""
from fractions import Fraction as Q
from math import ceil
from check_ym_joint_whitened_strip import compose, rowcol, find, bound
from check_ym_lifted_directed_strip import rows, coeff
from check_ym_mixed_wave_generated import Lift

# Degree-wise positive majorants for the sum over all square-free field labels
# in the actual BCH implementation, using complex colour l1 norm.
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,c):return tuple(c*x for x in a)
def prod(a,b):return (Q(0),a[0]*b[0],a[0]*b[1]+a[1]*b[0])
def bch(a,b):
    h=prod(a,b)
    return add(add(add(a,b),h),scale(add(prod(a,h),prod(b,h)),Q(1,3)))
def lift(v,q):
    # In the lifted chart l1 and l2 carry no crossing phase; r carries <=2.
    l=bch(v,v);r=scale(v,2);w=(Q(0),)*3
    for j in range(3):
        c=bch(bch(bch(l,w),r),q)
        w=w[:j]+(c[j],)+w[j+1:]
    return bch(v,w)


def run():
    _,_,A,B=rows(Lift(2));U,V,_,_=rows(Lift(1));D=compose(B,U);E=compose(B,V)
    a,d,e=map(coeff,(A,D,E));s=find(a,d);eps=bound(a,d,s);gap=1-2*eps-eps*eps
    L=14+49*rowcol(d);g=L*L/gap
    # v_*(p) = -L (C^sharp C)^-1 C^sharp E(p) q.
    # L depends on the REAL centre of the strip point, and is not differentiated.
    saddle=L*(1+eps)*rowcol(e,s)/gap
    # A unit colour/spatial input column has colour l1 <= 2 times its l2;
    # at most four labels; each external leg is bounded by saddle or 1.
    M=2*max(Q(1),saddle)
    v=(4*M,Q(0),Q(0));q=(Q(4),Q(0),Q(0))
    # First the outer chart, then the actual inner chart in the same supercell.
    links=lift(v,lift(v,q));f=scale(links,2)
    f=bch(bch(bch(f,f),f),f);f1,f2,f3=f
    nf=96*16;dimension=3*(720+45)
    Bmax=nf*f1*f2;Cmax=nf*(f1*f3+f2*f2/2+f1**4/24)
    # Each entry of the actual full-colour Hessian vertex is bounded by these
    # degree sums. Bound operator norms by dimension times max entry.
    b=dimension*Bmax;c=dimension*Cmax
    # Overestimate all mixed-pair multiplicities rather than use cancellation.
    det=dimension*(g*c+g*g*b*b)
    # Relative/pivot Haar at a single Cartan background, composed chart.
    # Each l1+l2 <=2M and phased r<=2M; covariance <=8M^2 per coarse link.
    # 720+45 relative spatial links, 64+4 pivot averages, colour amplitude in M.
    haar=(Q(765,3)+32*68)*M*M
    # Analytic complex internal strip and external disc; every needed summed
    # momentum (k, p, k-p, k+p) lies inside the certified joint strip.
    rho=s/4
    B2=det/rho**2;H2=haar/rho**2
    # Rational trapezoid tail bound: e^(-x) <= (1+x/n)^(-n).
    # Bound the all-winding alias sum by ((1+q)/(1-q))^4-1.
    def err(grid):
        n=256;z=(1+rho*grid/n)**(-n)
        return B2*(((1+z)/(1-z))**4-1)
    # Coarse illustrative budget only; a complete M^4 evaluation is impractical.
    target=Q(1,1000);grid=1
    while err(grid)>target:grid*=2
    assert err(grid)<=target and (grid==1 or err(grid//2)>target)
    print('relative saddle norm upper',float(saddle),flush=True)
    print('joint determinant integrand envelope',float(det),flush=True)
    print('external Taylor radius and internal strip',rho,float(rho),flush=True)
    print('p^2 integrand envelope',float(B2),'Haar p^2 upper',float(H2),flush=True)
    print('power-two M sufficient quadrature tail <=1/1000',grid,'nodes',grid**4,flush=True)
    print('tail at that M',float(err(grid)),flush=True)
    print('PASS directed analytic envelope ONLY; sample roundoff, all-depth and AF unpaid',flush=True)
    return B2,H2,rho
if __name__=='__main__':run()
