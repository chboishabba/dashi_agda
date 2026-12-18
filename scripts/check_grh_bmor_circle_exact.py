"""DASHI exact scalar audit of BMOR pp.14–19 (arXiv:2005.02989v1).
Original BMOR attribution retained. No sampled floating-point inference.
Individual analytic majorants are separate inputs.
"""
import sympy as S
from math import comb
Q=S.Rational
x,u=S.symbols('x u')

def positive(expr,a,b=None):
    num,den=S.fraction(S.cancel(expr))
    for p in (num,den):
        P=S.Poly(p,x)
        if b is None:
            cs=S.Poly(P.as_expr().subs(x,a+u),u).all_coeffs()
        else:
            C=S.Poly(P.as_expr().subs(x,a+(b-a)*u),u)
            n=C.degree()
            cs=[sum(C.nth(j)*Q(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
        assert all(c>0 for c in cs),(expr,a,b,cs)

def cos_partial(t,n):
    return sum((-1)**j*t**(2*j)/S.factorial(2*j) for j in range(n+1))

# Original middle-range parameters: exhibit the angular discrepancy,
# then prove the corrected bound across the entire compact interval.
eta=18/(10+9*x)
c=1+505/(111*x+430)
r=Q(149,140)+747/(36*x+283)
z=(1+eta-c)/r
assert z.subs(x,6)<-Q(7,100)
assert cos_partial(Q(81,50),5)>-Q(7,100) # lower bound for cos(1.62)
positive(z+Q(3,40),Q(299,50),Q(28))
assert cos_partial(Q(33,20),6)<-Q(3,40) # upper bound for cos(1.65)
# Convexity certificate: cos theta >= -.505 on [0,2.1], log 2 > .69.
assert cos_partial(Q(21,10),7)>-Q(101,200)
assert 2*sum(Q(1,3)**(2*j+1)/Q(2*j+1) for j in range(3))>Q(69,100)
assert -Q(101,200)+Q(69,100)*(1-Q(101,200)**2)>0
print('PASS corrected middle angle <=1.65; printed <=1.62 counterexample; convexity scalar')

# L*_j is exactly affine in cos and sin. One primitive handles k4,k5,k6.
t,j,c,r,a,b=S.symbols('t j c r a b',real=True)
A=-4+Q(7,19)*((j+c)**2+r*r+4)
B=Q(14,19)*r*(j+c)
C=Q(10,19)*r
L=2*r*S.sin(t)-4+Q(7,19)*((j+c+r*S.cos(t))**2+(r*S.sin(t)-2)**2)
assert S.trigsimp(S.expand(L-(A+B*S.cos(t)+C*S.sin(t))))==0
P=a*A*t+(a*B+b*A)*S.sin(t)-a*C*S.cos(t)+b*B*(t/2+S.sin(2*t)/4)+b*C*S.sin(t)**2/2
assert S.trigsimp(S.expand(S.diff(P,t)-(a+b*S.cos(t))*L))==0
print('PASS 2 exact circle primitive identities')

# The published individual k4/k5 rational majorants alone do not
# imply the printed 75/1024 aggregate at T=5/7 as ell tends to infinity.
# Use a slightly larger aggregate, then rerun the final scalar envelope.
B4=(-50*x*x-1411*x+18281)/(512*x*x+63962*x+800695)
B5=(-42*x*x-15293*x-961048)/(512*x*x+113665*x+3255348)
positive(-Q(23,128)-B4-B5,Q(1351,50))
F=1/(14*(x-Q(1,5)))+Q(1,1024)-Q(23,128)/(x+2)
assert F.subs(x,Q(5,7))>Q(75,1024)
positive(Q(76,1024)-F,Q(5,7))
print('PASS conservative T-dependent budget 76/1024; separate published 75/1024 not inferred')

A=(178*x*x+17909*x+80807)/(4*(128*x*x+9637*x+164296))
A+=(798*x*x+135589*x+80396)/(16*(32*x*x+3105*x+38735))
A+=(-1135*x*x-214796*x+149201)/(512*x*x+75117*x+496726)
A+=(-182*x*x-118430*x+79045)/(512*x*x+91562*x+599789)
A+=Q(635,1024)-9*(113745*x+25384532)/(64*(512*x*x+150141*x+7149852))
A+=Q(491,1024)-(3346893*x+33179656)/(512*(512*x*x+21113*x+208616))+Q(76,1024)
sl=Q(22737,100000)-Q(238413,2**20)-Q(1,2**20)-Q(1,2**22)
lg=2-Q(1365+529,1024)
assert sl>0 and lg>0

def log_lo(v):
    k=0
    while v>=2:
        v/=2; k+=1
    def core(w):
        t=(w-1)/(w+1)
        return 2*sum(t**(2*j+1)/Q(2*j+1) for j in range(12))
    return core(v)+k*core(Q(2))

a=Q(1351,50); count=0
while a<1024:
    b=min(a*Q(5,4),Q(1024))
    positive(sl*x+lg*log_lo(1+a)-Q(1,2)-A,a,b)
    a=b; count+=1
positive(sl*x+lg*log_lo(1+a)-Q(1,2)-A,a)
print('PASS final large-range scalar envelope with 76/1024:',count,'compact intervals + infinite ray')
