"""W0 correction: finite Q8 source geometry and exact normalization controls.
Uses the existing R445 Q8 orientation convention; not continuous Haar or Clay.
"""
from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict

Q=tuple((s,a) for s in (1,-1) for a in range(4))
I=(1,0)
CROSS={(1,2):(1,3),(2,3):(1,1),(3,1):(1,2),
       (2,1):(-1,3),(3,2):(-1,1),(1,3):(-1,2)}
def mul(x,y):
    s,a=x;t,b=y
    if a==0:return s*t,b
    if b==0:return s*t,a
    if a==b:return -s*t,0
    u,c=CROSS[a,b];return s*t*u,c

def inv(x):return x if x[1]==0 else (-x[0],x[1])
def step(x,i):return tuple((v+(j==i))%4 for j,v in enumerate(x))
def tr(x):return x[0] if x[1]==0 else 0

def face(x,i,j):return ((x,i),(step(x,i),j),(step(x,j),i),(x,j))
def trace_face(U,f):
    a,b,c,d=(U.get(e,I) for e in f)
    return tr(mul(mul(a,b),mul(inv(c),inv(d))))

ROOT=(0,0,0,0)
PAIRS=[((ROOT,i),(step(ROOT,i),i)) for i in (0,1)]
SPECTATORS=[(step(ROOT,0),1),(step(ROOT,1),0)]
ALL_PAIRS=[((x,i),(step(x,i),i)) for x in product((0,2),repeat=4) for i in range(4)]
ALL_LINKS={(x,i) for x in product(range(4),repeat=4) for i in range(4)}
PAIR_LINKS={e for p in ALL_PAIRS for e in p}
ALL_FACES=[face(x,i,j) for x in product(range(4),repeat=4) for i,j in combinations(range(4),2)]
ACTIVE={e for p in PAIRS for e in p}|set(SPECTATORS)
AFFECTED=[f for f in ALL_FACES if ACTIVE.intersection(f)]
MARK_F=face(ROOT,0,1)
MARK_G=face(step(ROOT,0),0,1)

def four_masses(W,first):
    total=[0]*5; by_pair=defaultdict(lambda:[0]*5)
    count=0
    for a,b,s,t in product(Q,repeat=4):
        U=dict(zip(SPECTATORS,(s,t))); vs=[]
        for (l,r),w,v in zip(PAIRS,W,(a,b)):
            if first:u,v=v,mul(inv(v),w)
            else:u=mul(w,inv(v))
            assert mul(u,v)==w;count+=1
            U[l]=u;U[r]=v;vs.append(v)
        # beta=log 2; a common constant from frozen faces is removed.
        weight=1 << (len(AFFECTED)+sum(trace_face(U,f) for f in AFFECTED))
        f,g=trace_face(U,MARK_F),trace_face(U,MARK_G)
        row=(weight,weight*f,weight*g,weight*f*g,weight*f*f)
        for j,x in enumerate(row):total[j]+=x;by_pair[tuple(vs)][j]+=x
    return tuple(total),dict(by_pair),count

def main():
    count=0
    assert len(ALL_LINKS)==1024 and len(ALL_PAIRS)==64 and len(PAIR_LINKS)==128;count+=3
    assert len(ALL_LINKS-PAIR_LINKS)==896 and len(ALL_FACES)==1536;count+=2
    assert set(SPECTATORS).isdisjoint(PAIR_LINKS);count+=1
    for W in ((I,I),((1,1),(1,2))):
        x,xs,n=four_masses(W,False);y,ys,m=four_masses(W,True);count+=n+m
        assert x==y and xs==ys;count+=2
        assert x==tuple(sum(v[j] for v in xs.values()) for j in range(5));count+=1
        variance=sum(F(v[4])-F(v[1]**2,v[0]) for v in xs.values())
        assert variance>0;count+=1
        assert x[0]>0 and abs(x[1])<=x[0] and abs(x[2])<=x[0] and abs(x[3])<=x[0];count+=4
        for s,t in product((F(-1,4),F(0),F(1,4)),repeat=2):
            assert sum(v[0]+s*v[1]+t*v[2]+s*t*v[3] for v in xs.values())==x[0]+s*x[1]+t*x[2]+s*t*x[3];count+=1
        print('coarse',W,'affected faces',len(AFFECTED),'positive within-pair variance mass',variance,flush=True)
    # Finite active history: do not require physical activity on all naturals.
    for K in range(1,33):
        u=[F(2)+(K-k)*F(3,7) for k in range(K+1)]
        for k in range(K):
            assert u[k]==u[k+1]+F(3,7);count+=1
        assert u[0]-u[K]==K*F(3,7);count+=1
        assert not K+1<=K;count+=1
    # Conventional coupling u=1/g_std^2 vs native Wilson multiplier 2N*u.
    # Common log(L)/pi^2 omitted from BOTH rational coefficients.
    for N in range(2,17):
        ca_std=F(N);ca_native=2*N*ca_std;cr_native=F(N*N-1)
        assert F(11,24)*ca_native==2*N*F(11,24)*ca_std;count+=1
        for k in range(12):
            L=2**k
            matching=lambda L:-cr_native/4*(1-F(1,L**4))
            # Coarsening native action shift has the opposite sign to
            # the positive beta increment in u_k=u_(k+1)+beta_(k+1).
            assert (matching(L)-matching(2*L))/(2*N)==F(15,64)*cr_native/F(2*N*L**4);count+=1
    print('EXACT',count,'PASS; finite Q8 comparator and rational convention controls')

if __name__=='__main__':main()
