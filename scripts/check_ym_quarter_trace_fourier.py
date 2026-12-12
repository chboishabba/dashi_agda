from fractions import Fraction as F
from itertools import product
from random import Random

checks = 0
roots = ((1,0),(0,1),(-1,0),(0,-1))

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def abs2(a): return a[0]**2+a[1]**2

def dft(v,k):
    out = (F(0),F(0))
    for j,x in enumerate(v): out=add(out,mul(roots[(-k*j)%4],x))
    return out

# Actual finite periodic probability fixture; not continuous Wilson.
for L in (8,12):
    q=L//4; H=L//2
    states=list(product((-1,1),repeat=L))
    index={x:i for i,x in enumerate(states)}
    weights=[3**sum(x[j]==x[(j+1)%L] for j in range(L)) for x in states]
    Z=sum(weights)
    def ip(a,b): return sum(w*x*y for w,x,y in zip(weights,a,b))/Z
    def Q(v,keep):
        den={}; num={}; keys=[]
        for x,w,y in zip(states,weights,v):
            key=tuple(x[j] for j in keep); keys.append(key)
            den[key]=den.get(key,0)+w; num[key]=num.get(key,F(0))+w*y
        return [num[k]/den[k] for k in keys]
    def rot(v,k): return [v[index[x[k:]+x[:k]]] for x in states]
    for U in ([F(x[1]-x[2]) for x in states], [F(x[1]*x[2]-x[2]*x[3]) for x in states]):
        # Both placements inside the open half, rotated by H into its complement.
        m=Q(U,(0,H)); m2=rot(m,H); U2=rot(U,H)
        assert m2==Q(U2,(0,H)); checks+=len(states)
        assert ip(m,m2)==ip(U,U2); checks+=1
        # Quarter boundaries separate U and U2 only for support strictly inside quarter.
        if L==12 and U==[F(x[1]-x[2]) for x in states]:
            a=Q(U,(q,3*q)); b=Q(U2,(q,3*q))
            assert ip(a,b)==ip(U,U2); checks+=1
            assert ip(m,m2)**2<=ip(a,a)*ip(b,b); checks+=1
        orbit=[rot(m,k*q) for k in range(4)]
        modes=[]
        for k in range(4):
            z=[dft([(orbit[j][i],F(0)) for j in range(4)],k) for i in range(len(states))]
            modes.append([(a/4,b/4) for a,b in z])
        norm=[sum(w*abs2(z) for w,z in zip(weights,v))/Z for v in modes]
        assert sum(norm)==ip(m,m); checks+=1
        assert norm[0]+norm[2]==(ip(m,m)+ip(m,m2))/2; checks+=1
        assert norm[1]+norm[3]==(ip(m,m)-ip(m,m2))/2; checks+=1
        assert norm[1]==norm[3]; checks+=1
        for i in range(len(states)):
            assert sum(z[i][0] for z in modes)==m[i] and sum(z[i][1] for z in modes)==0; checks+=1
# Fourier alias-symbol lower/upper and temporal geometric Cauchy controls.
rng=Random(369)
for _ in range(128):
    a=[(F(rng.randint(-5,5),7),F(rng.randint(-5,5),7)) for j in range(4)]
    A=[dft(a,k) for k in range(4)]
    assert sum(abs2(v) for v in A)==4*sum(abs2(v) for v in a); checks+=1
    aliases=[[F(rng.randint(1,9),10) for _ in range(3)] for k in range(4)]
    sym=[sum(v) for v in aliases]
    val=sum(s*abs2(v) for s,v in zip(sym,A))/4
    assert min(sym)*sum(abs2(v) for v in a)<=val<=max(sym)*sum(abs2(v) for v in a); checks+=1
    q=F(rng.randint(1,99),100)
    v=[F(rng.randint(-8,8),9) for j in range(12)]
    assert sum(q**j*x for j,x in enumerate(v))**2<=sum(x*x for x in v)/(1-q*q); checks+=1
# Marginal-null joint information lives in both possible antipodal parities.
for parity in (1,-1):
    states=list(product((-1,1),repeat=8))
    vals=[F(x[0]*x[5]+parity*x[4]*x[1]) for x in states]
    for keep in ((0,1),(4,5)):
        for key in product((-1,1),repeat=2):
            assert sum(v for x,v in zip(states,vals) if tuple(x[j] for j in keep)==key)==0; checks+=1
    assert sum(v*v for v in vals)>0; checks+=1
    for x,v in zip(states,vals):
        y=x[4:]+x[:4]
        assert y[0]*y[5]+parity*y[4]*y[1]==parity*v; checks+=1
print(f'PASS {checks} exact rational/integer controls')
