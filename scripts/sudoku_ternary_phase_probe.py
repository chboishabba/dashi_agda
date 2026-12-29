from itertools import product
from random import Random
N=729;OBS=(15,51,60,53)
def add(*xs):return tuple(map(sum,zip(*xs)))
def omega(x):a,b=x;return -b,a-b
def omega2(x):return omega(omega(x))
def transform(x,inverse=False):
    x=x.copy();stride=1
    for _ in range(6):
        for base in range(0,N,stride*3):
            for j in range(stride):
                a,b,c=(x[base+j+i*stride] for i in range(3))
                lo=add(a,omega2(b),omega(c));hi=add(a,omega(b),omega2(c))
                x[base+j]=add(a,b,c)
                x[base+j+stride]=hi if inverse else lo
                x[base+j+2*stride]=lo if inverse else hi
        stride*=3
    return x
def phase(k,i):
    dot=0
    for _ in range(6):dot+=(k%3)*(i%3);k//=3;i//=3
    return ((1,0),(-1,-1),(0,1))[dot%3]
def observed(i):
    s=0
    for a in reversed(range(6)):
        if i%3:s|=1<<a
        i//=3
    return any(s&t==s for t in OBS)
rng=Random(369)
for _ in range(32):
    x=[rng.randrange(2) for i in range(N)];z=transform([(v,0) for v in x])
    assert transform(z,True)==[(N*v,0) for v in x]
    for k in [0,1,27,364,728]:
        assert z[k]==add(*(phase(k,i) for i,v in enumerate(x) if v))
    for i in (0,1,80,81,364,728):
        sign=1-2*x[i];x[i]^=1
        z=[add(v,tuple(sign*a for a in phase(k,i))) for k,v in enumerate(z)]
        assert z==transform([(v,0) for v in x])
x=[0]*N
for r,c in product(range(9),repeat=2):x[(r*9+c)*9+(r*3+r//3+c)%9]=1
z=transform([(v,0) for v in x]);assert z[0]==(81,0) and all(v==(0,0) for i,v in enumerate(z) if i and observed(i))
fractional=[(0,0)]*N;fractional[0]=(81,0)
assert all(v==(81,0) for v in transform(fractional,True))
bad=z.copy();bad[364]=add(bad[364],(1,0));assert not observed(364);assert any(v not in ((0,0),(729,0)) for v in transform(bad,True))
print('32 exact roundtrips, 160 direct character comparisons, 192 relative toggle comparisons; valid/fractional/null-mode controls pass')
