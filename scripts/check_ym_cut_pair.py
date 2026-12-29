"""TG128. Exact discrete bridge, noncommuting gauge and recentering controls."""
from fractions import Fraction as Q
from itertools import product
from math import prod
import sympy as sp
n=0
def ck(v):
    global n
    assert v
    n+=1

# Length 16, site cuts 0,8. The two half scores on each cut are reflected.
# Noncommuting spatial diagonal held throughout, positive temporal edges.
T=8
hist=list(product((0,1),repeat=T+1))
def moments(a,b,g):
    slots={}
    for w in hist:
        val=prod((a if i==0 else b if i==7 else 5) if w[i]==w[i+1] else 1
                 for i in range(T))
        val*=g**(w[0]+w[-1]+2*sum(w[1:-1]))
        H=slots.setdefault((w[0],w[-1]),[0,0,0])
        for k,c in enumerate((1,w[2]-2*w[4]+w[6],Q(w[2]-w[6],2))):
            H[k]+=val*c
    Z=sum(h[0]**2 for h in slots.values())
    out=[]
    for k in (1,2):
        m=Q(sum(h[0]*h[k] for h in slots.values()),Z)
        v=Q(sum(h[k]**2 for h in slots.values()),Z)-m*m
        ck(v>=0)
        out.append((m,v))
    return Z,out,slots
def full(a,b,g):
    K=sp.Matrix([[a,g],[g,a*g*g]])
    L=sp.Matrix([[b,g],[g,b*g*g]])
    M=sp.Matrix([[5,g],[g,5*g*g]])
    return (K*M**6*L)
def score(H,J,Z,W,k,mu):
    # E0[(w-1)(F-mu)(Theta F-mu)] via both raw half insertions.
    return sum((J[x][k]-mu*J[x][0])**2/W-(H[x][k]-mu*H[x][0])**2/Z for x in H)
bad=0
for g in [1,2,3]:
    for path in [[(1,1),(2,1),(5,1),(5,3),(5,5)],
                 [(1,1),(1,4),(1,5),(3,5),(5,5)]]:
        data=[moments(a,b,g) for a,b in path]
        ck(all(v==0 for m,v in data[0][1]))
        ck(all(m==0 for m,v in data[-1][1]))
        for (a,b),(Z,obs,H) in zip(path,data):
            P=full(a,b,g)
            ck(all(P[x]==h[0] for x,h in H.items()))
            ck(sum(v*v for v in P)==Z)
        eps=Q(1,1234)
        rr=Q(1)
        for (Z,old,H),(W,new,J) in zip(data,data[1:]):
            r=(old[0][1]+eps)/(old[1][1]+eps)
            ck(rr==r)
            dif=[]
            for k,((m,v),(u,w)) in enumerate(zip(old,new),1):
                mid=(u+m)/2
                q=score(H,J,Z,W,k,mid)
                ck(q==w-v)
                wrong=score(H,J,Z,W,k,m)
                ck(wrong-q==(u-m)**2)
                bad+=wrong!=q
                dif.append(q)
            step=(dif[0]-r*dif[1])/(new[1][1]+eps)
            rr+=step
            ck(rr==(new[0][1]+eps)/(new[1][1]+eps))
        E,M=[v for m,v in data[-1][1]]
        D=M-E/4
        ck(D>0)
        eps=D/16
        ck(((E+eps)/(M+eps)>=Q(1,4))==(E/D>=Q(13,60)))
ck(bad>0)
print('three placements and paired cuts',n,'stale-mean failures',bad,flush=True)

# Q8 with exact Haar. Temporal gauge integral on a tree and a 4-cycle.
G=list(product(range(4),[-1,1]))
def mul(x,y):
    i,s=x;j,t=y
    return i^j,s*t*(1 if not i or not j or (i,j) in ((1,2),(2,3),(3,1)) else -1)
def inv(x):return (x[0],x[1] if x[0]==0 else -x[1])
def re(x):return x[1] if x[0]==0 else 0
I=(0,1)
def hol(A):
    h=I
    for a in A:h=mul(h,a)
    return h
for t in (Q(2),Q(3)):
    norm=sum(t**re(x) for x in G)/8
    lam=(t-1/t)/(8*norm)
    eta=(t+1/t-2)/(8*norm)
    for seed in range(5):
        A=[G[(seed+3*i)%8] for i in range(4)]
        B=[G[(seed*i+i*i)%8] for i in range(4)]
        tables=[{(x,y):t**re(mul(mul(mul(a,y),inv(b)),inv(x)))/norm
                 for x,y in product(G,repeat=2)} for a,b in zip(A,B)]
        def integrate(edges):
            return sum(prod(tables[i][w[i],w[(i+1)%4]] for i in edges)
                       for w in product(G,repeat=4))/8**4
        ck(integrate([0,1,2])==1)
        u,v=hol(A),hol(B)
        # Three nontrivial one-dimensional characters + defining character.
        ck(integrate(range(4))==1+eta**4*(4*(u[0]==v[0])-1)+4*lam**4*re(u)*re(v))
print('gauge checkpoint',n,flush=True)

# All longitudinal lines and a transverse comb tree on each sparse layer.
# Strip degree-two paths and verify that what remains is a forest.
for N in (6,8,10,12,15):
    for L in (2,3,4,5):
        layers=list(range(0,N-L+1,L))
        allv=set(product(range(N),repeat=3))
        step=lambda x: ((x[0]+1)%N,x[1],x[2])
        unseen=allv.copy()
        forest={}
        def find(x):
            while forest.get(x,x)!=x:
                x=forest[x]
            return x
        for t,i,j in product(layers,range(N),range(N)):
            x=(t,i,j)
            y=x
            length=0
            while True:
                unseen.remove(y)
                y=step(y)
                length+=1
                if y[0] in layers:break
            ck(length>=L)
            if i+j:
                z=(t,i,j-1) if j else (t,i-1,0)
                u,v=find(x),find(z)
                ck(u!=v)
                forest[u]=v
        ck(not unseen)
        ck(len(forest)==len(layers)*(N*N-1))
        ck(len(layers)==N//L)
print(n,'exact checks PASS')
# Unicyclic small-chord coefficient on Q8. A single irrep first derivative.
h=sp.Symbol('h')
for k in (2,3,5):
    t=Q(k)
    norm=sum(t**re(x) for x in G)/8
    lam=(t-1/t)/(8*norm)
    for j in range(1,5):
        def law(a):
            v=[sp.Integer(a)**(1+re(x)) for x in G]
            return [w/sum(v) for w in v]
        px,pz=law(k),law(j)
        f=[re(x)+j*(x[0]==1) for x in G]
        mean=sum(a*b for a,b in zip(f,pz))
        chi=[2*re(x) for x in G]
        cov=sum(p*(v-mean)*c for p,v,c in zip(pz,f,chi))
        mu=sum(p*c for p,c in zip(px,chi))
        var=sum(p*(c-mu)**2 for p,c in zip(px,chi))
        # zeta = e^s = 1+h, so the derivative at 0 is unchanged.
        zeta=1+h
        den=zeta**2+6*zeta+1
        first=(zeta**2-1)/den
        other=(zeta-1)**2/den
        q=(t+1/t-2)/(8*norm)
        H=[];L=[]
        for x in G:
            row=[1+first*lam**3*4*re(x)*re(y)+other*q**3*(4*(x[0]==y[0])-1) for y in G]
            H.append(sum(p*a*b for p,a,b in zip(pz,f,row)))
            L.append(sum(p*a for p,a in zip(pz,row)))
        dot=lambda a,b:sum(p*u*v for p,u,v in zip(px,a,b))
        det=sp.cancel(dot(H,H)*dot(L,L)-dot(H,L)**2)
        ck(det.subs(h,0)==0)
        ck(det.diff(h).subs(h,0)==0)
        ck(det.diff(h,2).subs(h,0)/2==var*cov**2*lam**6/16)
print(n,'including unicyclic Taylor controls PASS')
# Binary tetrahedral control of the singlet and adjoint contractions.
# Use doubled integer coordinates, representing the 24 unit quaternions.
T2=[tuple(2*s*(i==k) for i in range(4)) for k in range(4) for s in (-1,1)]
T2+=list(product((-1,1),repeat=4))
def star(x):return (x[0],-x[1],-x[2],-x[3])
def qm(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return tuple(q//2 for q in (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
                               a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e))
def dot3(a,b):return Q(sum(x*y for x,y in zip(a[1:],b[1:])),4)
def chi(a,b):return qm(a,star(b))[0]
for a,b in product(T2,repeat=2):ck(qm(a,b) in T2)
for i in range(24):
    a,b,c,d=[T2[(i*j+k)%24] for j,k in [(1,1),(5,8),(7,5),(11,12)]]
    def read(x,y,h,k):return qm(qm(x,h),qm(star(y),star(k)))[0]
    flat=Q(sum(read(a,b,h,k)*read(c,d,h,k) for h,k in product(T2,repeat=2)),576)
    same=Q(sum(read(a,b,h,h)*read(c,d,h,h) for h in T2),24)
    ck(flat==Q(chi(a,c)*chi(b,d),4))
    ck(same==Q(a[0]*b[0]*c[0]*d[0],4)+Q(4,3)*dot3(a,c)*dot3(b,d))
    for t in (2,3):
        mass={h:Q(t)**Q(h[0],2) if h[0]%2==0 else (Q(2) if h[0]>0 else Q(1,2)) for h in T2}
        mass={h:Q(v) for h,v in mass.items()}
        z=sum(mass.values())
        adj=sum(v*(h[0]**2-1) for h,v in mass.items())/(3*z)
        avg=sum(read(a,b,h,k)*read(c,d,h,k)*mass[qm(h,star(k))]
                for h,k in product(T2,repeat=2))/(24*z)
        ck(avg==flat+adj*(same-flat))
print(n,'including shared-path controls PASS')
