#!/usr/bin/env python3
"""DASHI / Johl Brown: EP Theorem 29 scalar certificate using reflected mass.
Conditional on actual Perron, completed derivative, GRH and digamma inputs.
mpmath.iv is a trusted directed interval backend, not a kernel receipt.
"""
from fractions import Fraction as F
from mpmath import iv
import sympy as S
iv.dps=35
V=iv.mpf; pi=iv.pi; e=iv.exp(1)
a=V('.577'); C=V(169)/72; D=V(65)/12
# Elementary bounds for the full far-left estimate.
# gamma >= H_N-log(N+1), a lower bound from the integral comparison.
gamma_lo=sum(V(1)/n for n in range(1,1001))-iv.ln(V(1001))
assert (V('3.570')+gamma_lo-1-pi).a>0
assert (8-pi-2).a>0
assert (iv.exp(a*iv.ln(2))+V('8.509')).a>10
# Right-hand cap log x and reflected cutoff count use earlier ordinary proofs.
# Direct normalized margin (divide by x^.423/log x); common central term cancels.
# Q=log q >=1, V0=log(1+L)>0 is a lower bound on log log(qx).
# Polynomial coefficient comparison in Q after replacing log log(qx) by V0.
def coeff(L):
    p=iv.exp(a*L); H=p+V('9.509'); h=p+V('7.509')
    f=p/H; g=p/h; E=iv.exp(-L/2); m=iv.ln(H)+V('.5'); w=iv.ln(1+L)
    # Preserve leading Perron slack separately (1-f).
    r2=C; r1=2*C*m+D; r0=C*m*m+D*m+1+6/h**2+3*pi/(4*h)
    z=g*iv.exp(-2*L)/pi
    B2=V('2.064')-e/pi*g*r2
    B1=V('2.382')*L+V('32.449')*w+V('6.570')+E*L*V('1.255')-e/pi*g*r1-g*E*L*V(13)/6-z
    B0=V('1.363')*(1-f)*L**3+(V('14.712')-V('12.294')*f-2*e/pi*g)*L**2+V('18.610')*L*w+V('8.018')*L+V('127.562')*w*w-V('1.720')*w+V('79.146')+E*L*(V('13.962')*L+V('8.4')*w+V('8.510'))-f*(V('7.032')*L+V('5.823')+V('12.624')*E*L**2+V('.893')*E*L+E**2*L*(L+1))-e/pi*g*r0-g*E*L*V(13)/6*m-z*(3*iv.ln(H/2)+iv.ln(pi)+V('4.570')+8/h)
    # Q=1+u, u>=0. Allow constant and linear cancellation at Q=1.
    return B2,2*B2+B1,B2+B1+B0

def box(l,h):
    def x(q):return V(q.numerator)/q.denominator
    return V([x(l).a,x(h).b])
lo=F(6931471805599453,10**16)
assert box(lo,lo).b<iv.ln(V(2)).a
stack=[(lo,F(32),0)]; count=0; depth=0; minima=None
while stack:
    l,h,k=stack.pop(); cs=coeff(box(l,h))
    if all(x.a>0 for x in cs):
        count+=1;depth=max(depth,k)
        minima=[x.a for x in cs] if minima is None else [min(v,x.a) for v,x in zip(minima,cs)]
    else:
        assert k<26,(l,h,cs)
        m=(l+h)/2;stack.extend(((l,m,k+1),(m,h,k+1)))
print('PASS compact cells',count,'depth',depth,'coefficient margins',minima,flush=True)
# Infinite tail L>=32. All bounds below follow by monotonicity of
# L^k exp(-bL) beyond k/b. Use V0>=1, keep positive Q*V0 and
# use 127.562*w^2-1.720*w>=0. Bound f,g by 1, e/pi<.866.
L0=V(32); E0=iv.exp(-L0/2)
assert (V('9.509')*iv.exp(-a*L0)).b<V('.001')
assert (e/pi).b<V('.866')
assert (V(6)/81+3*pi/36).b<1
assert (V('12.624')*E0*L0**2+V('.893')*E0*L0+E0**2*L0*(L0+1)).b<1
# band <= Q+1 on entire tail (split m=.577L+.501).
assert (V(13)/6*E0*L0).b<1
assert (V(13)/6*E0*(a*L0**2+V('.501')*L0)).b<1
# far <= Q+1 (use H log <= .577L+.001; omit negative -log2).
assert (iv.exp(-2*L0)/pi).b<1
assert (iv.exp(-2*L0)/pi*(3*(a*L0+V('.001'))+iv.ln(pi)+V('4.570')+V(8)/9)).b<1
assert iv.ln(1+L0).a>1
Q,L=S.symbols('Q L'); R=S.Rational
m=Q+R('.577')*L+R('.501')
upper=(R('12.294')+R('1.732'))*L**2+R('7.032')*L+R('5.823')+1+R('.866')*(R(169,72)*m*m+R(65,12)*m+2)+2*(Q+1)
lower=R('14.712')*L**2+(R('18.610')+R('8.018')+R('2.382')*Q)*L+R('32.449')*Q+R('2.064')*Q**2+R('6.570')*Q+R('79.146')
u,v=S.symbols('u v'); poly=S.Poly(S.expand(lower-upper).subs({L:u+32,Q:v+1}),u,v)
assert all(c>0 for c in poly.coeffs()),poly
print('PASS infinite tail L>=32; shifted polynomial coefficients positive',poly,flush=True)
