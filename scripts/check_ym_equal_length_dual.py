"""TG119: exact equal-length Chebyshev dual acquisition."""
import sympy as s
from itertools import product
from fractions import Fraction as F
from pathlib import Path
import hashlib
n=0
def ck(p):
    global n
    assert bool(p)
    n+=1
t=s.Symbol('t')
for m in range(1,9):
    e=(-1)**m*s.Rational(2)**(1-2*m)*s.chebyshevt(m,2*t-1)
    p=s.Poly(s.expand(t*((1-t)**m-e)),t)
    ck(p.degree()<=m);ck(p.eval(0)==0)
    for j in range(41):
        v=s.Rational(j,40)
        ck(abs(p.eval(v)-v*(1-v)**m)<=s.Rational(2)**(1-2*m)*v)
    coeff=[F(p.nth(k)) for k in range(m+1)]
    # Positive spectral multipliers, signed marks and unequal outer pads.
    for seed in range(1,13):
        lam=[F(1),F(seed+1,seed+3),F(1,seed+4)]
        D=E=Q=ss=ws=err=early=F(0)
        for i,j in product(range(3),repeat=2):
            L,R=lam[i]**2,lam[j]**2
            A,B=L+R,R-L;v=(B/A)**2
            h=F((i+j+seed)*(i*j+1)%7-3)
            z=lam[i]**(seed%2)*lam[j]**((seed+1)%3)*h
            z0=(L*R)**m*z; x=B*z0; w=B*x/A
            y=A*sum(coeff[k]*A**(2*m-2*k)*B**(2*k)*z for k in range(m+1))/4**m
            ck(y==A**(2*m+1)*sum(coeff[k]*v**k for k in range(m+1))*z/4**m)
            if B==0:ck(y==0)
            D+=x*x;E+=B*B*x*x/(L*R);Q+=w*w
            ss+=y*y;ws+=w*y;err+=(w-y)**2;early+=(B*z)**2
        ck(err<=early/F(16**m));ck(Q<=D)
        if D and ss:
            cert=ws*ws/(ss*D)
            ck(cert<=Q/D);ck(cert>=Q/D-err/D);ck(cert<1)
            ck(E/D>=4*cert/(1-cert))
# Exact slow-transfer support: optimal certificate still collapses.
for k in (2,4,8,16,32,64):
    a=(1-F(1,k*k))**(2*k);q=((1-a)/(1+a))**2
    ck(q<=F(4,k*k));ck(4*q/(1-q)==(1-a)**2/a)
print(f'{n} exact rational assertions PASS')
b=Path(__file__).read_bytes();print('git blob',hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest())
