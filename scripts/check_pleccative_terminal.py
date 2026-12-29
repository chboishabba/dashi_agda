from fractions import Fraction as Q
from itertools import product

def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[0],-x[1])
def sub(x,y): return add(x,neg(y))
def mul(x,y):
    a,b=x;c,d=y
    return (a*c-b*d,a*d+b*c-b*d)
def norm(x):
    a,b=x;return a*a-a*b+b*b
R=((1,0),(0,1),(-1,-1)); Z=(0,0)
def ray(i,p): return tuple(p*t for t in R[i])
def coarse(x):
    a,b=x; v=(a,b,0); i,j,k=sorted(range(3),key=lambda t:v[t]);return ray(k,v[k]-v[j])
def pair(x): return coarse(x),coarse(neg(x))
def signop(x,y): return coarse(add(x,y))
V=[(Q(a,3),Q(b,3)) for a,b in product(range(-6,7),repeat=2)]
assert len(set(map(pair,V)))==len(V)
count=0
for x in V:
    p,q=pair(x);assert sub(p,q)==x
    if p!=Z and q!=Z: assert p!=q and not any(p==ray(i,max(abs(t) for t in p)) and q==ray(i,max(abs(t) for t in q)) for i in range(3))
    if x!=Z:
        a,b=x; n=norm(x);assert n>0
        inv=((a-b)/n,-b/n);assert mul(x,inv)==(1,0)
    for y in V:
        assert norm(mul(x,y))==norm(x)*norm(y)
        if x!=y: assert coarse(sub(x,y))!=Z or coarse(sub(y,x))!=Z
        count+=1
print('PASS',len(V),'antipodal codes and exact inverse checks;',count,'norm/context pairs')
# For integer magnitudes, parity is a homomorphism even across differing rays.
S=[Z]+[ray(i,n) for i in range(3) for n in range(1,13)]
def parity(x):return max(abs(t) for t in x)%2
for x,y in product(S,repeat=2):
    assert parity(signop(x,y))==(parity(x)+parity(y))%2
    assert parity(mul(x,y))==parity(x)*parity(y)
print('PASS',len(S)**2,'integer reflection addition/product checks')
