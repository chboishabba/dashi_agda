from itertools import product
from collections import defaultdict
from fractions import Fraction as F

checks=0
def ck(x):
    global checks
    assert x
    checks+=1

# Literal oriented link/plaquette ownership on periodic skeleton.
for b in (6,8,10):
    L=3*b
    def shift(x,d,s):
        return tuple((v+s)%L if j==d else v for j,v in enumerate(x))
    def face(x,d,j):
        return {(x,d),(shift(x,d,1),j),(shift(x,j,1),d),(x,j)}
    owner={}
    for root in product(range(0,L,b),repeat=4):
        for d in range(4):
            for k in range(b):
                x=shift(root,d,k)
                C=('star',root) if k==0 else (('star',shift(root,d,b)) if k==b-1 else ('single',x,d))
                ck((x,d) not in owner); owner[x,d]=C
    scopes=defaultdict(set); faces=defaultdict(set)
    for (x,d),C in owner.items():
        for j in range(4):
            if j==d: continue
            for p in (x,shift(x,j,-1)):
                f=face(p,d,j)
                ck({owner[e] for e in f if e in owner}=={C})
                faces[C].add(frozenset(f))
                scopes[C].update(e for e in f if e not in owner)
    for C in scopes: ck(len(faces[C])==(24 if C[0]=='star' else 6))
    times={C:{x[0] for x,d in scope} for C,scope in scopes.items()}
    for t in range(L):
        if not 2<=t%b<=b-3: continue
        crossing={C for C,ts in times.items() if t in ts and (t+1)%L in ts}
        expected={('single',(t,*sp),0) for sp in product(range(0,L,b),repeat=3)}
        ck(crossing==expected); ck(len(crossing)==27)
    seams=[t for t in range(L) if 2<=t%b<=b-3]
    # Distinct paired seams, full cut containment; all generated factors
    # crossing either boundary are exactly those with those local seam supports.
    for i,l in enumerate(seams):
        for r in seams[i+1:]:
            interval=set(range(l+1,r+1))
            actual={C for C,ts in times.items() if ts&interval and ts-interval}
            expected={('single',(t,*sp),0) for t in (l,r) for sp in product(range(0,L,b),repeat=3)}
            ck(actual==expected)

# Finite retained law with nonconstant whole-cut factors and bulk spectators.
# Exact integer orbit sums, including shared partition and signed product.
n=8; states=range(1<<n); masks=(3,135) # {0,1}, {7,0,1,2}
cutsets=((7,1),(6,2)); bulk=(0,3,4,5)
def bit(x,i): return (x>>i)&1
def edge(x,i): return 1+(i+1)*(1+bit(x,i))+2*bit(x,(i+1)%n)+3*bit(x,i)*bit(x,(i+1)%n)
def prodint(xs):
    r=1
    for x in xs:r*=x
    return r
def swap(x,y,m):
    d=(x^y)&m; return x^d,y^d
def mark(x,y): return (bit(x,0)-bit(y,0))*(bit(x,4)-bit(y,4))
def weights(x,y): return [prodint(edge(x,i)*edge(y,i) for i in ci) for ci in cutsets]
def rest(x,y): return prodint(edge(x,i)*edge(y,i) for i in bulk)
def w(x): return prodint(edge(x,i) for i in range(n))
Z=sum(map(w,states)); SA=sum(w(x)*bit(x,0) for x in states); SB=sum(w(x)*bit(x,4) for x in states); SAB=sum(w(x)*bit(x,0)*bit(x,4) for x in states)
seen=set(); total=0; signed=0
for x in states:
    for y in states:
        if (x,y) in seen: continue
        orbit=[]
        for e in range(4):
            u,v=x,y
            for j,m in enumerate(masks):
                if e>>j&1:u,v=swap(u,v,m)
            orbit.append((u,v))
        seen.update(orbit)
        plus=weights(x,y); minus=[weights(*swap(x,y,m))[j] for j,m in enumerate(masks)]
        M=mark(x,y); R=rest(x,y)
        for e,(u,v) in enumerate(orbit):
            ck(rest(u,v)==R); ck(mark(u,v)==(-1)**e.bit_count()*M)
            ck(weights(u,v)==[minus[j] if e>>j&1 else plus[j] for j in range(2)])
        den=R*prodint(a+b for a,b in zip(plus,minus)); num=R*M*prodint(a-b for a,b in zip(plus,minus))
        ck(den==sum(w(u)*w(v) for u,v in orbit)); ck(num==sum(w(u)*w(v)*mark(u,v) for u,v in orbit))
        stabilizer=4//len(set(orbit)); ck(den%stabilizer==0 and num%stabilizer==0)
        total+=den//stabilizer; signed+=num//stabilizer
ck(total==Z*Z); ck(F(signed,2*total)==F(SAB,Z)-F(SA*SB,Z*Z))
# Normalized covariance comparison for a rational positive no-defect tilt.
for k in range(1,21):
    p=[F(1,4)]*4; f=[-2,1,3,-1]; g=[3,-1,0,2]; W=[F(k,k+1),F(1,2),F(2,3),F(1)]
    E=lambda h:sum(a*b for a,b in zip(p,h))
    z=E(W); r=[x/z for x in W]; f0=[x-E(f) for x in f]; g0=[x-E(g) for x in g]
    cov=lambda q:E([q[i]*f[i]*g[i] for i in range(4)])-E([q[i]*f[i] for i in range(4)])*E([q[i]*g[i] for i in range(4)])
    ck(cov(r)-cov([1]*4)==E([(r[i]-1)*f0[i]*g0[i] for i in range(4)])-E([(r[i]-1)*f0[i] for i in range(4)])*E([(r[i]-1)*g0[i] for i in range(4)]))
print(f'PASS {checks} exact assertions')
