"""TG88: shared-boundary all-set bounds and normalized score deletion.
Exact finite probability and transfer controls, not Wilson equilibrium integration.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import factorial
from random import Random

n=0
def check(ok):
    global n
    assert ok
    n+=1

def subsets(items):
    for j in range(len(items)+1):
        yield from combinations(items,j)

# Shared-boundary rare activation. Given the boundary all copies are iid,
# but their unconditional bad sets are not independent.
for k in (2,3,4):
    for z in (2,3,4,5,8,16):
        rho=Q(1,z**k); R=k*Q(1,z)
        if R>=1: continue
        states=[((0,)*k,1-rho)]+[(v,rho/Q(k**k)) for v in product(range(1,k+1),repeat=k)]
        for I in subsets(tuple(range(1,k+1))):
            m=len(I)
            for j in range(k):
                p=sum(w for v,w in states if all(v[j]==i for i in I))
                check(p<=rho**m)
            p=sum(w for v,w in states if all(i in v for i in I))
            check(p<=R**m)
            mgf=sum(w*(1/R)**sum(i in v for i in I) for v,w in states)
            check(mgf<=2**m)
            if m==k:
                check(p==rho*Q(factorial(k),k**k))
                if z>=8: check(p>(k*rho)**k)
        # Exact marginal-energy Holder: use L=k log of integer factors.
        # The shared average has exponential equal to product of those factors.
        for I in subsets(tuple(range(1,k+1))):
            prod=lambda v:3**len(I)*2**sum(i==v for i in I)
            avg=sum(w*__import__('math').prod(prod(j) for j in v) for v,w in states)
            single=sum(w*prod(v[0])**k for v,w in states)
            check(avg<=single)

# Adaptive connected-animal union on an actual finite periodic graph.
# Conditional on B, each of two copies chooses a rare location on a ring.
# Exact dyadic mgf for all fixed connected sets and the maximum over animals.
for size in (3,4,5,6,7,8):
    rho=Q(1,64); R=Q(1,4); Delta=2
    states=[((-1,-1),1-rho)]+[(v,rho/Q(size**2)) for v in product(range(size),repeat=2)]
    animals={frozenset((i+j)%size for j in range(m)) for i in range(size) for m in range(1,size+1)}
    for m in range(1,size+1):
        check(sum(len(A)==m for A in animals)<=size*Delta**(2*(m-1)))
    def max_exp(v):
        return max([Q(1)]+[R**(-len(A.intersection(v)))*Q(1,4*Delta**2)**len(A) for A in animals])
    check(sum(w*max_exp(v) for v,w in states)<=1+size)
    # Marked density with cap Gamma, exact event transport.
    weights=[(v,w,(Q(5) if v[0]>=0 else Q(1))) for v,w in states]
    Z=sum(w*h for v,w,h in weights); Gamma=Q(5)/Z
    for m in range(1,size+1):
        event=lambda v:any(len(A)>=m and R**(-len(A.intersection(v))) >= (4*Delta**2)**len(A) for A in animals)
        p=sum(w for v,w in states if event(v)); pt=sum(w*h/Z for v,w,h in weights if event(v))
        check(pt<=Gamma*p)
        check(p<=4*size*Q(1,2)**m)

# Original full-period positive symmetric finite-transfer comparator.
# Half trajectories share endpoints, with literal return weight L^2/Z.
# Every calculation below is rational, including the derivative at s=0
# for K_s=K exp(-s local score), and explicitly moving marks.
rng=Random(369)
for rep in range(28):
    dim=2+rep%2; length=4
    K=[[Q(0) for j in range(dim)] for i in range(dim)]
    S=[[Q(0) for j in range(dim)] for i in range(dim)]
    for i in range(dim):
        for j in range(i,dim):
            K[i][j]=K[j][i]=Q(rng.randint(1,5)+(12 if i==j else 0),17)
            S[i][j]=S[j][i]=Q(rng.randint(0,5),3)
    h=[Q(rng.randint(-4,4),3) for i in range(dim)]
    h1=[Q(rng.randint(-3,3),4) for i in range(dim)]
    cells={}
    for path in product(range(dim),repeat=length+1):
        w=Q(1);s=Q(0)
        for a,b in zip(path,path[1:]):w*=K[a][b];s+=S[a][b]
        F=(h[path[0]]-2*h[path[2]]+h[path[4]],h[path[1]]-h[path[3]])
        G=(h1[path[0]]-2*h1[path[2]]+h1[path[4]],h1[path[1]]-h1[path[3]])
        cells.setdefault((path[0],path[-1]),[]).append((path,w,s,F,G))
    L={b:sum(row[1] for row in rows) for b,rows in cells.items()}
    Z=sum(x*x for x in L.values()); pi={b:l*l/Z for b,l in L.items()}
    def avg(b,fn):return sum(row[1]*fn(row) for row in cells[b])/L[b]
    u={b:tuple(avg(b,lambda row:row[3][i]) for i in range(2)) for b in cells}
    sb={b:avg(b,lambda row:row[2]) for b in cells}
    sbar=sum(pi[b]*sb[b] for b in cells)
    up={b:tuple(avg(b,lambda row:row[4][i]-row[2]*row[3][i])+sb[b]*u[b][i] for i in range(2)) for b in cells}
    V=[sum(pi[b]*u[b][i]**2 for b in cells) for i in range(2)]
    N=sum(V)
    if not N or not all(V):continue
    r=V[0]/N
    Vp=[sum(pi[b]*(2*u[b][i]*up[b][i]-2*(sb[b]-sbar)*u[b][i]**2) for b in cells) for i in range(2)]
    rdot=(Vp[0]-r*sum(Vp))/N
    a={b:((1-r)*u[b][0],-r*u[b][1]) for b in cells}
    check(sum(pi[b]*sum(x*x for x in a[b]) for b in cells)==N*r*(1-r))
    def response(b,row):return sum(a[b][i]*(row[4][i]-row[2]*row[3][i]) for i in range(2))
    check(rdot==2*sum(pi[b]*avg(b,lambda row:response(b,row)) for b in cells)/N)
    cap=max(sum((row[4][i]-row[2]*row[3][i])**2 for i in range(2)) for rows in cells.values() for row in rows)
    Mcap=max(sum(x*x for x in row[3]) for rows in cells.values() for row in rows)
    for c in range(dim):
        # Event depends on two conditionally iid paths, not just the one
        # carrying the differentiated mark. Integrate second path exactly.
        p2={b:avg(b,lambda row:int(row[0][2]==c)) for b in cells}
        def eb(b,row):return Q(1) if row[0][1]==c else p2[b]
        p=sum(pi[b]*avg(b,lambda row:eb(b,row)) for b in cells)
        tilt=sum(pi[b]*sum(x*x for x in u[b])/N*avg(b,lambda row:eb(b,row)) for b in cells)
        err=2*sum(pi[b]*avg(b,lambda row:response(b,row)*eb(b,row)) for b in cells)/N
        check(tilt<=Mcap/N*p)
        check(err**2<=4*r*(1-r)*cap*p/N)
        check(err**2/(4*r*(1-r))<=cap*p/N)
        # No replacement of the conditional law is needed after deletion.
        retained=2*sum(pi[b]*avg(b,lambda row:response(b,row)*(1-eb(b,row))) for b in cells)/N
        check(retained+err==rdot)
print(f'{n} exact controls PASS')
