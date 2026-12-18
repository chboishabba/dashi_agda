from itertools import product, permutations
from fractions import Fraction as F
from random import Random
from math import ceil
from collections import Counter
rng=Random(65)
# Phase repair on the actual cubic support, circle represented by integers modulo N.
N=1009
wrap=lambda x:(x+N//2)%N-N//2
perms=list(permutations(range(3)))
count=0
for _ in range(500):
 a,b,c=[[rng.randrange(N) for _ in range(3)] for i in range(3)]
 b[2]=(sum(a)-b[0]-b[1])%N;c[2]=(sum(a)-c[0]-c[1])%N
 x=[[a[i]-b[j]+rng.randrange(-3,4) for j in range(3)] for i in range(3)]
 y=[[b[j]-c[k]+rng.randrange(-3,4) for k in range(3)] for j in range(3)]
 z=[[c[k]-a[i]+rng.randrange(-3,4) for i in range(3)] for k in range(3)]
 eps=max([abs(wrap(x[i][j]+y[j][k]+z[k][i])) for i,j,k in product(range(3),repeat=3)]+[abs(wrap(sum(m[i][p[i]] for i in range(3)))) for m in (x,y,z) for p in perms])
 A=[-z[0][i] for i in range(3)];B=[y[j][0] for j in range(3)];C=[B[0]-y[0][k] for k in range(3)]
 xx=[[A[i]-B[j] for j in range(3)] for i in range(3)]
 yy=[[B[j]-C[k] for k in range(3)] for j in range(3)]
 zz=[[C[k]-A[i] for i in range(3)] for k in range(3)]
 assert all(abs(wrap(x[i][j]-xx[i][j]))<=eps for i,j in product(range(3),repeat=2))
 assert all(abs(wrap(y[i][j]-yy[i][j]))<=4*eps for i,j in product(range(3),repeat=2))
 assert all(abs(wrap(z[i][j]-zz[i][j]))<=2*eps for i,j in product(range(3),repeat=2))
 # correct potential sums, no division or phase unwrapping
 db=wrap(sum(A)-sum(B));dc=wrap(sum(C)-sum(A))
 assert abs(db)<=4*eps and abs(dc)<=7*eps
 B[2]+=db;C[2]-=dc
 out=[[[A[i]-B[j] for j in range(3)] for i in range(3)],[[B[j]-C[k] for k in range(3)] for j in range(3)],[[C[k]-A[i] for i in range(3)] for k in range(3)]]
 assert all(wrap(sum(m[i][p[i]] for i in range(3)))==0 for m in out for p in perms)
 assert all(wrap(out[0][i][j]+out[1][j][k]+out[2][k][i])==0 for i,j,k in product(range(3),repeat=3))
 assert max(abs(wrap(m[i][j]-n[i][j])) for m,n in zip((x,y,z),out) for i,j in product(range(3),repeat=2))<=15*eps
 count+=1
print('circle repair fixtures',count)
# exact dyadic/ramified twiddle factor in integer exponents (denominator 3^n)
def D(v):return (v[0]+v[1],-v[0]+2*v[1])
def DT(v):return (v[0]-v[1],v[0]+2*v[1])
def adj(v):return (2*v[0]-v[1],v[0]+v[1])
def apply(fun,v,n):
 for _ in range(n):v=fun(v)
 return v
cnt=0
for n in range(1,8):
 mod=3**n
 ys=[(0,0)]
 for _ in range(n-1):ys=[(DT(y)[0]+d,DT(y)[1]) for y in ys for d in (-1,0,1)]
 for y in ys:
  for d,t in product((-1,0,1),repeat=2):
   delta=apply(DT,(t,0),n-1);v=apply(adj,(d,0),n)
   actual=(y[0]+delta[0])*v[0]+(y[1]+delta[1])*v[1]
   base=y[0]*v[0]+y[1]*v[1]
   assert (actual-base-2*t*d*3**(n-1))%mod==0
   cnt+=1
print('fixed radix phase checks',cnt)
# Fourier saturation of independent spanning sets in a common binary plane
# threshold computed by integer inequality, compare exact set convolution
span=lambda a: __import__('functools').reduce(lambda s,x:s|{y^x for y in s},a,{0})
count=0
for r in range(1,9):
 m=1
 while (2**r-1)*(r-1)**m >= (r+1)**m:m+=1
 for _ in range(80):
  R={0}
  for i in range(m):
   b=[]
   for x in rng.sample(range(1,2**r),2**r-1):
    if x not in span(b):b.append(x)
    if len(b)==r:break
   S={0,*b};R={a^b for a in R for b in S}
  assert len(R)==2**r
  count+=1
 print('rank',r,'saturation copies',m)
print('spanning sumset controls',count)
# harmonic sign splitting: exact pointwise optimizer and constant-test Jensen
count=0
for _ in range(1000):
 h=[F(rng.randrange(1,30),10) for i in range(8)]
 f=[F(rng.randrange(11),10) for i in h]
 a=sum(x*y for x,y in zip(h,f));b=sum(x*(1-y) for x,y in zip(h,f))
 v=sum(x*y*(1-y) for x,y in zip(h,f))
 assert v<=a*b/(a+b)
 for t in [F(0),F(1,3),F(1)]:
  assert sum(x*(t*t*y+(1-t)**2*(1-y)) for x,y in zip(h,f))-v==sum(x*(t-(1-y))**2 for x,y in zip(h,f))
 count+=1
print('harmonic disintegration controls',count)
