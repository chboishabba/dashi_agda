from fractions import Fraction as Q
import sympy as s
import mpmath as mp
mp.mp.dps=45
z,k=s.symbols('z k',positive=True)
score=z/(2*k*(2*k-z))
assert s.simplify(s.diff(score,z)-1/(2*k-z)**2)==0
# Exact positive symmetric stochastic transfer; linear mark misses slow mode.
J=s.ones(3)/3
v=s.Matrix([1,-2,1]); w=s.Matrix([-1,0,1]); X=s.Matrix([0,1,2]); f=s.Matrix([0,s.Rational(1,4),s.Rational(3,4)])
r=s.Rational(3,4); t=s.Rational(1,4)
K=J+r*v*v.T/6+t*w*w.T/2
assert all(e>0 for e in K)
assert K*s.ones(3,1)==s.ones(3,1)
assert K*v==r*v and K*w==t*w
xc=X-J*X; fc=f-J*f
assert (v.T*xc)[0]==0 and (v.T*fc)[0]==s.Rational(1,4)
assert max(f[1]-f[0],f[2]-f[1])==s.Rational(1,2)
checks=0
for n in range(1,21):
    for u in (xc,fc):
        actual=(u.T*K**n*(s.eye(3)-K)**2*u)[0]/3
        exact=((u.T*v)[0]**2*r**n*(1-r)**2/6+(u.T*w)[0]**2*t**n*(1-t)**2/2)/3
        assert actual==exact;checks+=1
assert (fc.T*K**8*(s.eye(3)-K)**2*fc)[0]>(xc.T*K**8*(s.eye(3)-K)**2*xc)[0]
print(f'{checks} exact transfer checks PASS; symbolic radial derivative PASS')
# Diagnostic only: analytic bounds come from the density proof, not these numbers.
for x in map(mp.mpf,['0.001','0.01','0.1','1','3','6','12','24','60','120','600','6000']):
    m=mp.besseli(2,x)/mp.besseli(1,x)
    mp_=1-3*m/x-m*m
    loss=1-m-x*mp_
    assert 0<loss<1
    print(mp.nstr(x,6),mp.nstr(loss,12),mp.nstr(x*x*loss,12))
