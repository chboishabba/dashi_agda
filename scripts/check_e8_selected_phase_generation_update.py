"""Johl Brown / DASHI, ChatGPT-assisted. Independent local SymPy/Fraction audit.
Classical trigonometric identities, cyclotomic polynomials and Cauchy-Schwarz
retain prior art. No Agda, Rust, SHA or native-session acceptance claim.
Original simple-root Gram and Coxeter order from exceptional_e8_centralizer_transport.py.
"""
import sympy as S
from fractions import Fraction
from random import Random

x,a,b,g,u=S.symbols('x a b g u')
assert S.expand((a-S.Rational(1,2))*b-S.Rational(1,2)*(2*a*b-b))==0
assert S.expand((b+b)**2-(4*(S.Rational(1,4)+b*b)-1))==0
assert S.expand(3*a*a*b-b**3-((4*a*a-1)*b+b*(1-a*a-b*b)))==0
assert S.expand((2*g-1)**2-(4*(g*g-g-1)+5))==0
assert S.expand(1+2*(a*a-b*b)-(2*a+((2*a)**2-2*a-1)+2*(1-a*a-b*b)))==0
p=S.cyclotomic_poly(30,x)
assert S.expand((x**3+1)*(x**5+1)*p-(x+1)*(x**15+1))==0
G=S.eye(8)*2
for i,j in [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(2,7)]: G[i,j]=G[j,i]=-1
C=S.eye(8)
for i in range(8):
    T=S.eye(8); T[i,:]=T[i,:]-G[i,:]; C=T*C
assert C.charpoly(x).as_expr()==p
assert C**30==S.eye(8)
F=S.eye(8)+C**6+C**24
assert F*F==F+S.eye(8)
assert F.charpoly(x).as_expr()==S.expand((x*x-x-1)**4)
mode_checks=0; classes={}
for m in [1,7,11,13,17,19,23,29]:
    assert S.rem(p.subs(x,x**m),p,x)==0
    v=S.rem(1+x**(6*m)+x**(24*m),p,x)
    assert S.rem(v*v-v-1,p,x)==0
    expected=S.rem(1+x**6+x**24,p,x)
    if m%5 in (1,4): assert v==expected; cls='physical'
    else: assert S.expand(v+expected-1)==0; cls='internal'
    classes.setdefault(cls,[]).append(m);mode_checks+=3
print({'symbolic_identities':6,'original_matrix_checks':4,'mode_checks':mode_checks,'classes':classes})
rng=Random(369); checks=0; replacements=0; preserved=0
for trial in range(128):
    x=[Fraction(rng.randrange(-12,13),8) for _ in range(24)]
    w=[Fraction(rng.randrange(-12,13),8) for _ in range(24)]
    sector=lambda a,p: tuple(a[i] for i in range(len(a)) if i%8//2==p)
    pack=lambda a,b,p:(sector(a,p),sector(b,p))
    energy=lambda t: sum(v*v for v in t)
    def cert(a,b,p):
        xx,ww=pack(a,b,p);return (xx,ww,energy(xx),energy(ww))
    c=[cert(x,w,p) for p in range(4)]
    mask=trial%16; y=x.copy(); z=w.copy()
    for i in range(len(x)):
        if mask&(1<<(i%8//2)):
            y[i]+=Fraction(rng.randrange(-5,6),16)
            z[i]+=Fraction(rng.randrange(-5,6),16)
    d=[cert(y,z,p) if mask&(1<<p) else c[p] for p in range(4)]
    for p in range(4):
        assert d[p]==cert(y,z,p);checks+=1
        if mask&(1<<p): replacements+=1
        else: assert d[p] is c[p];preserved+=1
    for opened in range(16):
        err=sum(abs(sum(v*u for v,u in zip(d[p][0],d[p][1]))) for p in range(4) if not opened&(1<<p))
        for p in range(4):
            if not opened&(1<<p):
                dot=sum(v*u for v,u in zip(d[p][0],d[p][1]))
                assert dot*dot<=d[p][2]*d[p][3];checks+=1
        kept=sum(sum(v*u for v,u in zip(d[p][0],d[p][1])) for p in range(4) if opened&(1<<p))
        assert abs(sum(v*u for v,u in zip(y,z))-kept)<=err;checks+=1
print({'update_checks':checks,'changed_replacements':replacements,'unchanged_carries':preserved,'fixtures':128,'scope':'exact rational model only; no native binary or cryptographic protocol run'})
