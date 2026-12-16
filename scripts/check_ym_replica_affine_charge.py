"""PM34-36: exact replica charge expansion and affine row-span controls.
Finite algebra only; no Wilson continuum or subcriticality test.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

checks=0
def ck(x):
    global checks
    assert x
    checks+=1

def chi(a,x): return (-1)**((a&x).bit_count()%2)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def conj(x): return (x[0],-x[1],-x[2],-x[3])
def trace(q,f): return mul(mul(q[f[0]],q[f[1]]),mul(conj(q[f[2]]),conj(q[f[3]])))[0]
def walsh(v):
    a=list(map(Q,v)); n=len(a); h=1
    while h<n:
        for i in range(0,n,2*h):
            for j in range(i,i+h): a[j],a[j+h]=a[j]+a[j+h],a[j]-a[j+h]
        h*=2
    return [x/n for x in a]

# Actual two distinct Wilson plaquettes sharing one raw link; signs
# are literal replica exchanges, not physical spin or center signs.
rng=Random(369)
axes=[tuple(int(i==j) for i in range(4)) for j in range(4)]
q8=axes+[tuple(-x for x in a) for a in axes]
faces=[(0,1,2,3),(0,4,5,6)]
for seed in range(32):
    u=[rng.choice(q8) for _ in range(7)]; v=[rng.choice(q8) for _ in range(7)]
    A=[]; K=[]; W=[]
    for x in range(128):
        q=[v[i] if x>>i&1 else u[i] for i in range(7)]
        r=[u[i] if x>>i&1 else v[i] for i in range(7)]
        z=[trace(q,f) for f in faces]; zz=[trace(r,f) for f in faces]
        A.append(2*(z[0]+zz[0])+3*(z[1]+zz[1]))
        # Exact compensated partial two-face star at common positive link.
        def stress(q,z):
            st=[conj(mul(mul(q[f[1]],conj(q[f[2]])),conj(q[f[3]]))) for f in faces]
            rr=tuple(2*a+3*b for a,b in zip(*st)); t=dot(q[0],rr)
            ck(t==2*z[0]+3*z[1]); return 10*(5-t)-dot(rr,rr)+t*t
        K.append(stress(q,z)-stress(r,zz)); W.append(z[0]*z[1]-zz[0]*zz[1])
    aa,kk,ww=map(walsh,(A,K,W))
    for mask in range(128):
        if mask.bit_count() not in (0,2,4): ck(aa[mask]==0)
        if mask.bit_count()%2==0: ck(kk[mask]==ww[mask]==0)
        ck(A[mask]==sum(a*chi(j,mask) for j,a in enumerate(aa)))
        ck(K[mask]==sum(a*chi(j,mask) for j,a in enumerate(kk)))

# Positive satisfied-constraint expansion with exact base-two couplings.
# exp(J chi) -> 2^(j chi), j integer, signed allowed.
def affine(rows):
    basis={}
    for mask,b in rows:
        while mask:
            p=mask.bit_length()-1
            if p not in basis: basis[p]=(mask,b); break
            a,c=basis[p]; mask^=a; b^=c
        else:
            if b: return None
    return basis

def character(basis,mask):
    b=0
    while mask:
        p=mask.bit_length()-1
        if p not in basis: return 0
        a,c=basis[p]; mask^=a; b^=c
    return (-1)**b

for n in range(4,8):
    masks=[m for m in range(1,1<<n) if m.bit_count() in (2,4)]
    for seed in range(12):
        terms=[(a,rng.choice([-2,-1,1,2])) for a in rng.sample(masks, min(7,len(masks)))]
        # Full partition and all character numerators with common factor removed.
        direct=[Q(0)]*(1<<n)
        for x in range(1<<n):
            w=2**sum(j*chi(a,x)+abs(j) for a,j in terms)
            for h in range(1<<n): direct[h]+=w*chi(h,x)
        expanded=[0]*(1<<n); absolute=[0]*(1<<n)
        for act in range(1<<len(terms)):
            selected=[(a,j) for i,(a,j) in enumerate(terms) if act>>i&1]
            bs=affine([(a,int(j<0)) for a,j in selected]); coeff=1
            for a,j in selected: coeff*=2**(2*abs(j))-1
            sol=[x for x in range(1<<n) if all(chi(a,x)==(1 if j>0 else -1) for a,j in selected)]
            if bs is None: ck(not sol); continue
            count=2**(n-len(bs)); ck(len(sol)==count)
            for h in range(1<<n):
                val=character(bs,h); ck(sum(chi(h,x) for x in sol)==count*val)
                expanded[h]+=coeff*count*val; absolute[h]+=coeff*count*abs(val)
                if h.bit_count()%2: ck(val==0)
        for h in range(1<<n):
            ck(direct[h]==expanded[h]); ck(abs(expanded[h])<=absolute[h]<=expanded[0])
# Connected hyperedge but two-site charge is not in its row span.
b=affine([(15,0)])
ck(character(b,3)==0); ck(character(b,15)==1)
# Frustrated cycle: contradictory sign constraints have zero weight.
ck(affine([(3,0),(6,0),(5,1)]) is None)
# Consumer-relative quotient: weighted class aggregation on each affine
# constraint fibre, not ordinary connectivity or a uniform sign claim.
for n in range(4,8):
    for seed in range(12):
        root=rng.randrange(1<<n)
        masks=[m for m in range(1,1<<n) if m.bit_count() in (2,4)]
        rows=[(a,int(chi(a,root)<0)) for a in rng.sample(masks,5)]
        bs=affine(rows); assert bs is not None
        sol=[x for x in range(1<<n) if all(chi(a,x)==(-1)**b for a,b in rows)]
        def reduce(a):
            for p,(r,b) in sorted(bs.items(),reverse=True):
                if a>>p&1: a^=r
            return a
        w={a:Q(rng.randrange(-4,5),3) for a in range(1<<n) if a.bit_count()%2}
        k={a:Q(rng.randrange(-4,5),5) for a in rng.sample(list(w),min(5,len(w)))}
        def aggregate(z):
            out={}
            for a,v in z.items():
                c=reduce(a); out[c]=out.get(c,0)+v*chi(a,root)
            return out
        W,K=aggregate(w),aggregate(k)
        f=lambda z,x: sum(v*chi(a,x) for a,v in z.items())
        ck(sum(f(w,x)*f(k,x) for x in sol)/len(sol)==sum(v*W.get(a,0) for a,v in K.items()))
        ck(sum(f(w,x)**2 for x in sol)/len(sol)==sum(v*v for v in W.values()))
        ck(sum(f(w,x) for x in sol)==sum(f(k,x) for x in sol)==0)
print(f'{checks} exact assertions PASS')
