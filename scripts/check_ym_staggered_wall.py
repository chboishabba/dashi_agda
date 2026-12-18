"""TG126. Finite periodic wall and exact polynomial tests, no Wilson simulation."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from math import prod
import sympy as s
count=0
def ck(ok):
    global count
    assert ok
    count+=1

def inner(x,y):
    return sum(p*a*b for p,a,b in zip(mu,x,y))
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def project(x,ids):
    z=defaultdict(int)
    num=defaultdict(int)
    keys=[tuple(w[i] for i in ids) for w in states]
    for p,a,k in zip(mu,x,keys):
        z[k]+=p
        num[k]+=p*a
    return tuple(Q(num[k],z[k]) for k in keys)

# The sampled wall chain has inhomogeneous step lengths with the exact
# spatial transition K^r for each arc of a common original ring.
for gaps in [(1,)*8,(1,2,3,1)*2,(1,2,1,3,2,1,3,1)]:
    for seed in (1,2,3):
        K=s.Matrix([[3+seed,1],[1,2]])
        rows=[(K**g).tolist() for g in gaps]
        states=list(product(range(2),repeat=8))
        mu=[int(prod(M[w[i]][w[(i+1)%8]] for i,M in enumerate(rows))) for w in states]
        ck(sum(mu)==(K**sum(gaps)).trace())
        A=(0,2,4,6)
        B=(1,3,5,7)
        for r in range(3):
            f=tuple(Q((sum((i+r)**2*w[i] for i in range(8))+seed)%7-3) for w in states)
            a=project(f,A)
            b=project(a,B)
            loss=inner(f,f)-inner(b,b)
            total=0
            for ids in (A,B):
                for i in ids:
                    keep=tuple(j for j in range(8) if j!=i)
                    residual=sub(b,project(b,keep))
                    if ids==A:
                        ck(inner(residual,residual)==0)
                    total+=inner(residual,residual)
            ck(total<=4*loss)
            ck(inner(sub(b,project(b,A)),sub(b,project(b,A)))<=total)
            # Compression R=P_A P_B P_A, f may be outside ran P_A.
            rf=project(b,A)
            ck(inner(f,rf)==inner(b,b))
            ck(inner(f,sub(f,rf))==loss)
        # A one-site signed source and a contact-free outward step.
        f=tuple(w[2]-w[4] for w in states)
        ck(project(project(f,B),(0,6))==project(f,(0,6)))
print('staggered projection checkpoint',count,flush=True)

# Long periodic two-state zero-field chain. Single spin prediction is
# c*(left+right), c=lambda/(1+lambda^2). Work in the exact linear span.
def add(x,y,a=1,b=1):
    return [a*v+b*w for v,w in zip(x,y)]
def P(x,parity):
    return [v+c*(x[i-1]+x[(i+1)%N]) if i%2==parity else Q(0)
            for i,v in enumerate(x)]
def R(x):
    return P(P(P(x,0),1),0)
def endpoint(x):
    # E[spin_i|spin_0,spin_T] on first half.
    assert not any(x[T+1:])
    return tuple(sum(v*lam**j*(1-lam**(2*(T-j)))/(1-lam**(2*T))
                     for i,v in enumerate(x[:T+1]) if v
                     for j in [i if side==0 else T-i]) for side in (0,1))
def corr(x,y):
    return sum(a*b*C[abs(i-j)] for i,a in enumerate(x) if a
               for j,b in enumerate(y) if b)
def theta(x):
    return [x[-i] for i in range(N)]
T=48
N=2*T
for lam in (Q(1,3),Q(2,3),Q(99,100)):
    c=lam/(1+lam**2)
    C=[(lam**j+lam**(N-j))/(1+lam**N) for j in range(N)]
    for weights in ([1,0,-2,0,1],[0,1,0,-1,0]):
        F=[Q(0)]*N
        for i,v in enumerate(weights):
            F[20+2*i]=Q(v)
        for n in range(1,5):
            eta=Q(1,4)
            scale=(1+eta)/(1-eta)
            def L(x):
                return add(R(x),x,2/(1-eta),-1)
            p,q=F,L(F)
            d,e=Q(1),scale
            for _ in range(1,n):
                p,q=q,add(L(q),p,2,-1)
                d,e=e,2*scale*e-d
            g=[v/e for v in q]
            v=P(P(g,0),1)
            ck(endpoint(v)==endpoint(F))
            ck(corr(theta(v),v)==corr(theta(F),F))
            ck(corr(v,v)<=corr(F,F))
            ck(corr(v,v)>=corr(theta(F),F))
            ck(corr(g,g)-corr(v,v)<=eta*corr(g,g)+corr(F,F)/e**2)
print('bridge checkpoint',count,flush=True)
t=s.Symbol('t')
for n in range(1,12):
    for eta in [Q(1,16),Q(1,4),Q(9,16)]:
        u=s.chebyshevt(n,(2*t-1-eta)/(1-eta)).expand()
        # interval [eta,1] shifted version for the loss variable 1-R
        p=s.Poly(u/u.subs(t,0),t)
        ck(p.eval(0)==1)
        for k in range(65):
            z=Q(k,64)
            v=abs(p.eval(z))
            ck(v<=1)
            if z>=eta:
                ck(v<=1/abs(u.subs(t,0)))
print(count,'exact assertions PASS')
from math import comb
for lam in (Q(1,2),Q(2,3),Q(99,100)):
    c=lam/(1+lam**2)
    C=[(lam**j+lam**(N-j))/(1+lam**N) for j in range(N)]
    F=[Q(0)]*N
    F[22],F[26]=1,-1
    L2=corr(F,F)
    D=corr(theta(F),F)
    ck(0<D<=L2)
    for n,k in [(4,5),(8,12),(8,20),(8,36)]:
        powers=[F]
        for _ in range(k):
            powers.append(R(powers[-1]))
        g=powers[-1]
        h=P(P(g,0),1)
        # Chebyshev truncation with discarded mass reassigned to 1.
        p=F
        q=add(R(F),F,2,-1)
        terms=[p,q]
        for _ in range(1,n):
            p,q=q,add(add(R(q),q,2,-1),p,2,-1)
            terms.append(q)
        a=[Q(comb(2*k,k+i)*(1 if i==0 else 2),4**k) for i in range(n+1)]
        tail=1-sum(a)
        a[0]+=tail
        short=[sum(w*t for w,t in zip(a,col)) for col in zip(*terms)]
        v=P(P(short,0),1)
        ck(endpoint(v)==endpoint(F))
        ck(corr(theta(v),v)==D)
        ck(corr(sub(h,v),sub(h,v))<=4*tail**2*L2)
        ck(abs(corr(theta(h),h)-D)<=4*tail*L2)
        val=corr(h,h)
        prev=corr(g,g)
        ck(0<val<=prev<=L2)
        ck(prev**(2*k+1)<=L2*val**(2*k))
        ck((prev-val)*(2*k+1)<=L2)
        # Conditional variance sum over odd spins given all other spins.
        sigma=1-2*c*c*(1+C[2])
        ck(sigma*sum(x*x for x in h)<=4*(prev-val))
print(count,'total incl. true long updates PASS')
# Every shifted short partition: deleting any subset of B walls and
# conditioning on all A plus remaining B is bounded by the slab sum.
for mask in range(16):
    keep=list(A)+[j for r,j in enumerate(B) if mask&(1<<r)]
    delta=sub(b,project(b,keep))
    ck(inner(delta,delta)<=total)
print(count,'total with shifted subpacket PASS')
