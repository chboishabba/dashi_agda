from fractions import Fraction as F
from itertools import product

checks = 0
def ck(ok):
    global checks
    assert ok
    checks += 1

# All weights are on the same positive folded reference measure.
ys = [F(1,10), F(1,2), F(3,4), F(9,10), F(99,100)]
f = lambda y: (1-y)**2/y
t = lambda y: ((1-y)/(1+y))**2
for j,J,weights in product(range(1,7),range(4),product((0,1,3),repeat=5)):
    Fstar = sum(weights)
    if not Fstar: continue
    a = [(1+y**J)*y**j*w for y,w in zip(ys,weights)]
    D = sum(a); E = sum(f(y)*w for y,w in zip(ys,a)); Q = sum(t(y)*w for y,w in zip(ys,a))/D
    for v,w in [(F(1,2),F(3,4)),(F(1,2),F(9,10)),(F(3,4),F(99,100))]:
        fast = sum(f(y)*p for y,p in zip(ys,a) if y<v)
        band = sum(p for y,p in zip(ys,a) if v<=y<=w)/D
        far = sum(p for y,p in zip(ys,a) if y<=w)/D
        err = 2*v**(j-1)*Fstar/D
        ck(fast/D<=err)
        ck(f(w)*band<=E/D)
        ck(E/D<=f(w)+f(v)*band+err)
        ck(E/D<=4*Q/(1-t(v))+err)
        ck(t(w)*far<=Q<=t(w)+far)
        ck(far<=2*w**j*Fstar/D)
# Uniform positive unbounded moment need not imply positive bounded contrast or far share.
for n in (4,8,16,32,64,128):
    y0=F(n-1,n); y1=F(1,n*n); p=F(1,n*n)
    E=(1-p)*f(y0)+p*f(y1)
    Q=(1-p)*t(y0)+p*t(y1)
    ck(E>=F(1,2)); ck(Q<=F(2,n*n)); ck(p<=F(1,n*n))
# Relative transfer reserve, using rational barriers lambda <= r^(b^k).
for r,s,b in product((F(1,2),F(2,3),F(3,4)),(F(4,5),F(9,10)),(2,3)):
    ck(r<s)
    for k in range(3):
        old=r**(b**k); new=s**(b**(k+1)); budget=new-old**b
        ck(budget>0); ck(old**b+budget==new)
print(f'{checks} exact rational assertions PASS')
