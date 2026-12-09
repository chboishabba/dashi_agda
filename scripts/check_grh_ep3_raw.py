from fractions import Fraction as F
from math import lcm, factorial
import sympy as s
L,Q=s.symbols('L Q'); R=s.Rational
M=Q+R('.577')*L+R('2.6')
P=R('14.026')*L**2+R('.866')*(R(169,72)*M**2+R(13,6)*M+2)+Q+4
C=R('14.704')*L**2+R('2.346')*L*Q+R('7.182')*L+R('2.033')*Q**2+R('13.447')*Q+R('24.352')
assert all(c>=0 for c in s.Poly(C-P,L,Q).coeffs())
oldD=R('14.712')*L**2+(R('2.382')*Q+R('17.323'))*L+R('2.064')*Q**2+R('22.7945')*Q+R('110.1765')
old=s.Poly(oldD-(P+Q),L,Q)
assert all(c>0 for c in old.coeffs())
assert R('12.624')+R(13,6)*R('.577')<14
assert R('.893')+R(13,6)*R('2.6')<7
assert F('.077')*F('2.6')*5>1
assert sum(F(1,factorial(k)) for k in range(5))>F('2.6')
assert F('1.443')*F('.69314718')>1
# Full half jump, uniform worst parity, all-level missing factors.
assert F('.463')+F('1.363')*5+F('.5')<F('8.250')
assert F('1.693')+F('2.346')<F('5.314')
assert F('11.946')+F('14.704')*5+F('7.182')<F('124.318')
assert F('2.033')<F('5.048') and F('13.447')<F('109.573') and F('24.352')<F('725.316')
assert F('1.443')+F('.5')<F('2.015')
assert 2+F(13,6)<F('4.179')
assert 8+F(2,3)+14*5+7+10+1 < F('108.563')
# Principal x<74: lcm checkpoints, exp(1) in [2.7,2.72].
checkpoints=[0,8,16,24,32,40,48,56,64,72,73]
for n in checkpoints:
    k=lcm(*range(1,n+1)) if n else 1
    assert k<=F('2.7')**(n+10)
    if n>=10: assert F('2.72')**(n-10)<=k
    print('checkpoint',n,k)
assert all(b-a<=8 for a,b in zip(checkpoints,checkpoints[1:]))
print('PASS raw polynomial coefficients, prior global polynomial, scalar comparisons, 11 exact lcm checkpoints')
