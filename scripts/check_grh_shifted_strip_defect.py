"""Independent classical scalar checks for the actual shifted Hadamard kernel.
No inference about actual zero locations; no proof-assistant execution.
"""
from fractions import Fraction as F
from itertools import product
import sympy as s
w,a,y,b,t=s.symbols('w a y b t',real=True)
K=(w-a)/((w-a)**2+y*y)+(w+a)/((w+a)**2+y*y)
K0=2*w/(w*w+y*y)
D=((w-a)**2+y*y)*((w+a)**2+y*y)
assert s.cancel(K-K0-2*w*a*a*(w*w-a*a-3*y*y)/((w*w+y*y)*D))==0
N=(1+t)*(1+t-b); P=(1+t+b)**2-4*b
assert s.expand(N-(1-b)*P-b*((1-b)*(2-b)+(2*b-1)*t+t*t))==0
assert s.expand(P-(1-b)*N-b*t*(5-b+t))==0
assert s.cancel((K/K0)-((w*w+y*y)*(w*w+y*y-a*a))/((w*w+y*y+a*a)**2-4*w*w*a*a))==0
# Scale-free comparison, signed difference, and exact near-window coercivity.
cases=0
for W,A,Y in product([F(13,20),F(3,4),F(1),F(3,2),F(3)], [F(i,64) for i in range(-32,33)], [F(i,32) for i in range(-96,97)]):
    k=(W-A)/((W-A)**2+Y**2)+(W+A)/((W+A)**2+Y**2)
    k0=2*W/(W**2+Y**2); defect=k-k0
    assert (1-A*A/(W*W))*k0<=k<=k0/(1-A*A/(W*W))
    assert (defect>0)==(A!=0 and W*W-A*A>3*Y*Y)
    assert (defect<0)==(A!=0 and W*W-A*A<3*Y*Y)
    if abs(A)<=W/2 and abs(Y)<=W/4:
        assert defect>=A*A/(4*W**3)
    cases+=1
print('PASS: 4 symbolic identities;',cases,'exact rational controls')
# Midpoint convexity of atan(d/w) for w,d>0; exact derivative proof.
d=s.symbols('d',positive=True)
v=s.symbols('v',positive=True)
f=s.atan(d/v)
assert s.simplify(s.diff(f,v,2)-2*d*v/(v*v+d*d)**2)==0
# Numerical diagnostics of the integrated window (not directed bounds).
import mpmath as mp
mp.mp.dps=40
count=0
for W,A,T,delta,eta in product(['.65','1','2','10'],['0','.125','.49'],['0','1','100'],['.01','1','20'],['-1','0','1']):
    W,A,T,delta,eta=map(mp.mpf,(W,A,T,delta,eta));Y=T*eta;H=T+delta
    def window(v):return mp.atan((H+Y)/v)+mp.atan((H-Y)/v)
    observed=window(W-A)+window(W+A)
    assert observed+mp.mpf('1e-37')>=2*window(W)>=4*mp.atan(delta/W)-mp.mpf('1e-37')
    count+=1
print('PASS: midpoint convexity identity;',count,'40-digit finite-window diagnostics')
