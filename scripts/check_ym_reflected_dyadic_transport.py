from fractions import Fraction as F
from itertools import product

checks = 0
def check(ok):
    global checks
    assert ok
    checks += 1

# Two-state positive transfer with eigenvalues 1,r, spin mark flips eigenstates.
# On the original period N, C(t)=(r^t+r^(N-t))/(1+r^N).
def cov(r, N, t):
    t %= N
    return (r**t + r**(N-t))/(1+r**N)

def g(m, r):
    return sum((r**k for k in range(m)), F(0))/m

def S(m, r):
    return m*g(m, r)

def cross(a, b, c):
    return sum((x*y*c(t-u) for t,x in a.items() for u,y in b.items()), F(0))

def window(m, b, u):
    return {u+1+l*b:F(1 if l<m else -1,m) for l in range(2*m)}

for r, i, j, b, m in product([F(1,5),F(1,2),F(4,5),F(19,20)],
                             [3,7,11],[3,8,12],[2,4],[1,2,4]):
    T=i+j+b; N=2*T; w=2+(2*m-1)*b
    if w>T: continue
    Z=1+r**N
    D=(r**(2*i)+r**(2*j))*(1-r**b)**2/Z
    for u in range(T-w+1):
        v=T-w-u
        if u>i-1 or v>j-1: continue
        a=window(m,b,u); reflected={(-t)%N:x for t,x in a.items()}
        Y2=(r**(2*(u+1))+r**(2*(v+1)))*g(m,r**b)**2*(1-r**(m*b))**2/Z
        R=cross(a,reflected,lambda t:cov(r,N,t))
        check(R==Y2)
        check(R>=D*(g(m,r**b)*S(m,r**b))**2)
        distance=min(min((t-s)%N,(s-t)%N) for t in a for s in reflected)
        check(distance==2*(min(u,v)+1))
        check(abs(R)<=4*2*r**distance) # simple l1 bound; Schur checked below
        # independent retained and private chains, h=R+X+RX; Q keeps R history
        for p in [F(1,3),F(2,3)]:
            full=lambda t:cov(p,N,t)+cov(r,N,t)+cov(p,N,t)*cov(r,N,t)
            ret=lambda t:cov(p,N,t)
            priv=lambda t:cov(r,N,t)*(1+cov(p,N,t))
            U=cross(a,reflected,full); V=cross(a,reflected,ret); W=cross(a,reflected,priv)
            check(U==V+W)
            # Entrywise private tail <=4*r^cyclicdistance, two points per shell.
            cap=8*r**distance/(1-r)
            check(abs(W)<=cap*sum(x*x for x in a.values()))
            check(sum(x*x for x in a.values())==F(2,m))
        # A diagonal contact on a full history has zero reflected payment.
        check(cross(a,reflected,lambda t:F(int(t%N==0)))==0)

# Dyadic scale sum, exact private/contact budget and balanced blank guard.
for m0,J,L in product([1,2,3],[1,2,3,4],[0,1,5]):
    ms=[m0*2**l for l in range(J)]
    check(sum(F(2,m) for m in ms)==F(4,m0)*(1-F(1,2**J)))
    for i,j,b in product([2,8,20],[2,9,25],[2,4]):
        for m in ms:
            T=i+j+b; w=2+(2*m-1)*b
            feasible=any(L<=u<=i-1 and L<=T-w-u<=j-1 for u in range(max(0,T-w+1)))
            check(feasible==(min(i-1,j-1)>=L and T-w>=2*L))

# Slow controls: even perfect private removal cannot create a physical gap.
prev=F(1)
for n in [4,8,16,32,64]:
    r=1-F(1,n*n); b=2*n
    q=((1-r**b)/(1+r**b))**2
    check(0<q<prev); prev=q
print(f'{checks} exact rational assertions PASS')
