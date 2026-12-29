"""Johl Brown / DASHI. Exact EP3 all-character scalar assembly.
Uses the original exact rational log enclosure owner. No new RH theorem.
"""
from fractions import Fraction as F
from math import isqrt, factorial
from grh_ep_interval import log_bounds, SCALE, atan_bounds

# Exact finite principal Chebyshev patch: original prime powers, not primes.
pi_hi=16*atan_bounds(5,16)[1]-4*atan_bounds(239,16)[0]
assert pi_hi<F(22,7)
primes=[p for p in range(2,75) if all(p%d for d in range(2,isqrt(p)+1))]
minimum=F(100)
for n in range(1,75):
    lo=hi=F(0)
    for p in primes:
        l,h=log_bounds(p)
        z=p
        while z<=n:
            lo+=l;hi+=h;z*=p
    L,_=log_bounds(n)
    root=F(isqrt(n*SCALE*SCALE),SCALE)
    margin=root*L*L/(8*pi_hi)+F('1.6')-max(abs(lo-n),abs(hi-n))
    assert margin>0,(n,margin)
    minimum=min(minimum,margin)
print('PASS principal_integers=74 min_margin=',float(minimum))

# All characters, including principal, pay missing mass only once.
log2=log_bounds(2)[0]
assert log_bounds(3)[0]>1
assert F(1)/log2+F('.5')<F('2.015')
# Consequently Q/log2+1 < 2.015Q+.5 for Q>=log3>1.
# Certified elementary constants for the original rounding.
e_lo=sum((F(1,factorial(j)) for j in range(15)),F(0))
assert F('.077')*F('4.778')*e_lo>1
assert F('.0385')*F('9.556')*e_lo>1
z=F('1.56402205');v=F('.94802697');w=F('.949');u=F('.974')
assert log_bounds(F('4.778'))[1]<z
for a,cap in [(F('.077'),v),(F('.0385'),u)]:
    t=a*log2
    assert cap*sum((t**j/factorial(j) for j in range(10)),F(0))>1
assert log_bounds(log_bounds(6)[0])[0]>F('.583')
# EP Theorem 29 + Lemma 30 positive coefficient transport, existing formula.
checks=[
 (F('1.737')+F('1.363')*F('4.778'),F('8.250')),
 (F('1.693')+F('18.610')*F('.077')*w+F('2.382')*w,F('5.314')),
 (F('11.946')+F('14.712')*F('4.778')+F('18.610')*(F('4.778')*F('.077')+w*z)+F('8.018')*w,F('124.318')),
 (F('127.562')*F('.077')**2*w+F('32.449')*F('.077')*w+F('2.064')*w,F('5.048')),
 (F('127.562')*2*(F('.077')**2*F('9.556')*u+F('.077')*z*w)+F('32.449')*(F('4.778')*F('.077')+w*z)+F('6.570')*w,F('109.573')),
 ((F('79.146')-F('1.72')*F('.583'))*w+F('127.562')*((F('.077')*F('9.556'))**2+z*z*w+2*F('.077')*F('9.556')*z*u),F('725.316')),
]
assert all(a<b for a,b in checks)
# New reflected bound: both parities <=2Q+8, trivial tail <=1,
# principal patch 2.6/phi<=1.3. Thus pre-decay constant <=2Q+10.3.
c=2+(F('8.4')*F('.077')+F('1.255'))*v
d=F('10.3')+F('13.962')*F('4.778')+F('8.4')*F('.077')*F('4.778')+(F('8.4')*z+F('8.510'))*v
assert c<F('3.81') and d<101
# Stronger uniform R=3.81Q+101 <= previous 4.179Q+108.563, Q>=0.
# Compare to original R1 regions directly, retaining positive omitted terms.
assert F('3.81')*13+101 < F('3.679')*13+F('263.886')
assert log_bounds(400000)[0]>12 and log_bounds(400000)[1]<13
# q>=400000: 1.858Q^2 >= 1.858*12 Q > .131Q.
assert F('1.858')*12>F('.131')
# q>=10^29: .603Q^2 >= .603*12 Q > .131Q; log Q>0.
assert F('.603')*12>F('.131')
print('PASS scalar_coefficients=6 missing_mass_budget=1 uniform_R=3.81Q+101 original_R1_regions=3')
print('exact R coefficients:',c,d)
