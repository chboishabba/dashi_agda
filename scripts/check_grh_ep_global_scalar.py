from fractions import Fraction as F
from math import factorial
import sympy as s
import mpmath as mp
L,Q=s.symbols('L Q'); R=s.Rational
m=Q+R('.577')*L+R('2.6')
upper=R('14.026')*L**2+R('.866')*(R(169,72)*m*m+R(13,6)*m+2)+2*Q+4
lower=R('14.712')*L**2+(R('2.382')*Q+R('17.323'))*L+R('2.064')*Q**2+R('22.7945')*Q+R('110.1765')
P=s.Poly(s.expand(lower-upper),L,Q)
assert all(c>0 for c in P.coeffs())
print('positive coefficients:',P.terms())
assert F('.577')*F('.69314718')>F('.3999')
assert sum(F('.3999')**k/factorial(k) for k in range(6))>F('1.491')
assert sum(F('2.1')**k/factorial(k) for k in range(7))>8
assert 7*F('1.491')>F('9.509')
assert F('2.718282')/F('3.141592653589')<F('.866')
assert F('1.65')**2>F('2.718282')
assert 1+F('.69314718')>F('1.65')
assert sum(F('1.2')**k/factorial(k) for k in range(4))>F('3.141592653590')
assert F(6,81)+3*F('3.141592653590')/36<1
assert F('12.624')+F(13,6)*F('.577')<F('13.962')
assert F('.893')+F(13,6)*F('2.6')<F('8.510')
assert F(13,6)<F('1.255')+1
assert 3*F('2.1')+F('1.2')+F('4.570')+F(8,9)<13
assert F('1.731')/6+F(13,12)<2
# Numerical stress tests are independent diagnostics, not the proof.
mp.mp.dps=50
n=0
for l in [mp.log(2)]+[mp.mpf(k)/10 for k in range(7,321)]+[mp.mpf(k) for k in (40,64,100,1000,10000)]:
    p=mp.exp(mp.mpf('.577')*l); H=p+mp.mpf('9.509'); d=H-2
    E=mp.exp(-l/2); f=p/H; g=p/d
    for q in (1,2,5,10,100,1000,1000000):
        q=mp.mpf(q); M=q+mp.log(H)+mp.mpf('.5'); J=13*M/12; V=mp.log(q+l)
        B=f*(mp.mpf('1.363')*l**3+mp.mpf('12.294')*l**2+mp.mpf('12.624')*E*l**2+mp.mpf('.893')*E*l+E**2*l*(l+1))+2*mp.e/mp.pi*g*l*l+mp.e/mp.pi*g*(2*J*(J+1)+1+6/d**2+3*mp.pi/(4*d))+g*E*l*(mp.mpf(13)/6)*M+g*mp.exp(-2*l)/mp.pi*(3*mp.log(H/2)+q+mp.log(mp.pi)+mp.mpf('4.570')+8/d)
        T=mp.mpf('1.363')*l**3+mp.mpf('14.712')*l*l+mp.mpf('18.610')*l*V+(mp.mpf('2.382')*q+mp.mpf('8.018'))*l+mp.mpf('127.562')*V*V+(mp.mpf('32.449')*q-mp.mpf('1.720'))*V+mp.mpf('2.064')*q*q+mp.mpf('6.570')*q+mp.mpf('79.146')+E*l*(mp.mpf('13.962')*l+mp.mpf('8.4')*V+mp.mpf('1.255')*q+mp.mpf('8.510'))
        assert B<T
        n+=1
print('PASS 6 positive polynomial coefficients, 14 rational comparisons,',n,'numerical stresses')
