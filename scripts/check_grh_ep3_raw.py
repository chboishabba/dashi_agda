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
# Replay all six existing Taylor enclosure instances used by the integer budget.
rows=[('0.69314718','1.9999999988','1.9999999989','1.02189714863623522463','1.02189714863623522464'),('0.69314719','2.0000000188','2.0000000189','1.02189714895557808363','1.02189714895557808364'),('0.22314355','1.2499999983','1.2499999984','1.00699760555932903156','1.00699760555932903157'),('0.22314356','1.2500000108','1.2500000109','1.00699760587401578334','1.00699760587401578335'),('0.54508','1.7247463565','1.7247463566','1.01717965155917178852','1.01717965155917178853'),('1','2.7182818284','2.7182818285','1.03174340749910267093','1.03174340749910267094')]
for row in rows:
    x,l,u,p,q=map(F,row); z=x/32
    S=sum(z**k/factorial(k) for k in range(16)); e=z**16*17/(factorial(16)*16)
    assert p<=S-e and S+e<=q and l<=p**32 and q**32<=u
assert F('92.648')+F('16.2')<F('124.318')
assert F(25,6)<F('4.179') and 97<F('108.563')
print('PASS 24 exact Taylor premises; prime-power and floor remainder room')
# Finite independent numerical diagnostics, not analytic interval proofs.
import mpmath as mp
mp.mp.dps=45
raw=0
for l in [mp.log(2),mp.log(8)]+[mp.mpf(k)/10 for k in range(7,321)]+[mp.mpf(k) for k in (40,64,100,1000,10000)]:
    p=mp.exp(mp.mpf('.577')*l); H=p+mp.mpf('9.509'); d=H-2
    E=mp.exp(-l/2); f=p/H; g=p/d; X=mp.exp(l/2)
    for q in (1,2,5,10,100,1000,1000000):
        q=mp.mpf(q); m=q+mp.log(H)+mp.mpf('.5'); j=13*m/12
        B=f*(mp.mpf('1.363')*l**3+mp.mpf('12.294')*l**2+mp.mpf('12.624')*E*l**2+mp.mpf('.893')*E*l+E**2*l*(l+1))+2*mp.e/mp.pi*g*l*l+mp.e/mp.pi*g*(2*j*(j+1)+1+6/d**2+3*mp.pi/(4*d))+g*E*l*mp.mpf(13)/6*m+g*mp.exp(-2*l)/mp.pi*(3*mp.log(H/2)+q+mp.log(mp.pi)+mp.mpf('4.570')+8/d)
        U=mp.mpf('1.363')*l**3+mp.mpf('14.704')*l**2+mp.mpf('2.346')*l*q+mp.mpf('7.182')*l+mp.mpf('2.033')*q*q+mp.mpf('13.447')*q+mp.mpf('24.352')+E*l*(14*l+mp.mpf(13)/6*q+7)
        assert B<=U
        V=X*(mp.mpf('6.815')*l+mp.mpf('2.346')*q+mp.mpf('80.702')+(mp.mpf('2.033')*q*q+mp.mpf('13.447')*q+mp.mpf('24.352'))/l)+mp.mpf(13)/6*q+77
        assert mp.exp(l)/(p*l)*U<=V
        raw+=1
from math import gcd
primes=list(s.primerange(2,101))
abel=0
for q in (3,4,5,8,12):
    for a in range(q):
        if gcd(a,q)!=1: continue
        ps=[p for p in primes if p%q==a]
        for n in (2,3,7,8,15,32,73,99):
            for frac in (F(0),F(1,3),F(9,10)):
                t=mp.mpf(n)+mp.mpf(frac.numerator)/frac.denominator
                knots=[mp.mpf(2)]+[mp.mpf(p) for p in ps if 2<p<t]+[t]
                theta=lambda z:sum((mp.log(p) for p in ps if p<=z),mp.mpf(0))
                integral=sum((theta(u)*(1/mp.log(u)-1/mp.log(v)) for u,v in zip(knots,knots[1:])),mp.mpf(0))
                assert abs(theta(t)/mp.log(t)+integral-sum(p<=t for p in ps))<mp.mpf('1e-38')
                abel+=1
print('PASS',raw,'raw/scaled numerical cases and',abel,'actual progression Abel identities')
