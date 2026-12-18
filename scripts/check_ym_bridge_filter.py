"""TG162. Exact local filtering and minimum innovation controls. See the proof note."""
from itertools import product
from fractions import Fraction as Q
from math import exp, sinh, cosh, tanh
import sympy as s
checks=0
def test(x):
    global checks
    assert x
    checks+=1

x=s.symbols('x')
p,q=1,4*x-1
for m in range(1,25):
    test(q.subs(x,1)==2*m+1)
    test(s.expand((1-x)*q**2+x*(s.chebyshevu(m,2*x-1)-s.chebyshevu(m-1,2*x-1))**2-1)==0)
    p,q=q,s.expand((4*x-2)*q-p)
print('polynomial',checks,flush=True)
# Generic inhomogeneous, non-product conditional law on an open binary chain
N=10
X=list(product(range(2),repeat=N))
w=[Q(1) for z in X]
for k,z in enumerate(X):
    for i in range(N-1):
        w[k]*=1+(3*i+z[i]+5*z[i+1]+2*z[i]*z[i+1])%7
def norm(f):
    return sum(a*b*b for a,b in zip(w,f))
def sub(f,g):
    return [a-b for a,b in zip(f,g)]
def P(f,i):
    mask=1<<(N-i-1)
    return [(a*b+w[j^mask]*f[j^mask])/(a+w[j^mask]) for j,(a,b) in enumerate(zip(w,f))]
order=list(range(0,N,2))+list(range(1,N,2))
def R(f,seq):
    for i in seq:
        f=P(f,i)
    return f
def energy(f):
    return sum(norm(sub(f,P(f,i))) for i in range(N))
# Only delete interior variables. Endpoint conditional equalities then hold for any degree.
seq=[i for i in order if i not in (0,N-1)]
f=[Q(z[3]*z[4]-2*z[5]+z[6]*z[7]) for z in X]
def trace(g):
    return [sum(a*b for a,b,z in zip(w,g,X) if (z[0],z[-1])==k) for k in product(range(2),repeat=2)]
def A(g):
    return R(g,seq+seq[::-1])
p=f
q=[4*a-b for a,b in zip(A(f),f)]
for m in range(1,5):
    g=R([a/(2*m+1) for a in q],seq)
    test(trace(g)==trace(f))
    test(norm(g)<=norm(f))
    test((2*m+1)**2*sum(norm(sub(g,P(g,i))) for i in seq)<=4*norm(f))
    test(energy(g)>sum(norm(sub(g,P(g,i))) for i in seq))
    p,q=q,[4*a-2*b-c for a,b,c in zip(A(q),q,p)]
print('conditional',checks,flush=True)
# Ising on a ring. Directly enumerate bridge interiors; no spectral formula used for conditioning.
for t in [Q(1,3),Q(3,4),Q(99,100)]:
    L=6
    def K(a,b,n=1):
        return (1+a*b*t**n)/2
    C=[(t**(i-3)+t**(3-i))/2 for i in range(1,L)]
    S=[(t**(3-i)-t**(i-3))/2 for i in range(1,L)]
    def dot(a,b):
        return sum(i*j for i,j in zip(a,b))
    def proj(a,b):
        return [v*dot(a,b)/dot(b,b) for v in b]
    U=[1,0,-2,0,1]
    V=[0,1,0,-1,0]
    vals=[]
    for F,B in [(U,C),(V,S)]:
        G=proj(F,B)
        test(dot(G,G)<=dot(F,F))
        v=0
        for a,b in product([-1,1],repeat=2):
            h=k=0
            for z in product([-1,1],repeat=L-1):
                path=(a,)+z+(b,)
                wt=Q(1)
                for i in range(L):
                    wt*=K(path[i],path[i+1])
                h+=wt*dot(z,F)
                k+=wt*dot(z,G)
            test(h==k)
            v+=k*k
        vals.append(v/(1+t**(2*L)))
    test(vals[0]/vals[1]==(t-1/t)**2)
    # conditional residual of each spin orthogonal to all other spins
    for i,j in product(range(2*L),repeat=2):
        def cov(k):
            d=(k-j)%(2*L)
            return (t**d+t**(2*L-d))/(1+t**(2*L))
        c=cov(i)-t*(cov(i-1)+cov(i+1))/(1+t*t)
        test(c==((1-t*t)*(1-t**(2*L))/((1+t*t)*(1+t**(2*L))) if i==j else 0))
print('exact',checks,flush=True)
# Compare optimized E/D cost and actual BC5 ratio at fixed physical time
for mass in [1,.1,.01,.001]:
    for n in [4,16,64,256]:
        y=mass/n
        C2=sum(cosh(y*i)**2 for i in range(1-3*n,3*n))
        S2=sum(sinh(y*i)**2 for i in range(1-3*n,3*n))
        cost=tanh(y)*tanh(6*mass)*4*sinh(mass)**2/S2
        test(abs(cost*n*n/(4*mass*tanh(6*mass)*sinh(mass)**2/(sinh(6*mass)/(2*mass)-3))-1)<5/n)
    print(mass,4*sinh(mass)**2,4*sinh(mass)**2*S2/C2,cost*n*n)
print('PASS',checks)

# TG115: compare a single cut of the marked arc with two bracketing cuts.
# Fix both endpoints. The independent return arc drops from mixed cumulants.
def mean(rows,j):
    return sum(z[0]*z[j] for z in rows)/sum(z[0] for z in rows)
def moment(rows,indices):
    from math import prod
    mu={i:mean(rows,i) for i in indices}
    return sum(z[0]*prod(z[i]-mu[i] for i in indices) for z in rows)/sum(z[0] for z in rows)
def split(rows,key):
    groups={}
    for z in rows:
        groups.setdefault(key(z),[]).append(z)
    return [[sum(z[0] for z in g),*(mean(g,j) for j in (1,2,3)),
             moment(g,[1,2]),moment(g,[1,3]),moment(g,[2,3]),moment(g,[1,2,3])] for g in groups.values()]
for left,right in product([-1,1],repeat=2):
    for coef in [(1,0,-2,0,1),(0,1,0,-1,0)]:
        rows=[]
        for z in product([-1,1],repeat=9):
            y=(left,)+z+(right,)
            from math import prod
            wt=Q(prod(8+3*a*b+a+2*b for a,b in zip(y,y[1:])))
            rows.append((wt,dot(coef,z[2:7]),z[0],z[-1],z[1],z[-2]))
        both=split(rows,lambda z:z[4:])
        test(all(not any(z[4:]) for z in both))
        target=moment(rows,[1,2,3])
        test(target==moment(both,[1,2,3]))
        one=split(rows,lambda z:z[4])
        correction=moment(one,[2,5])
        test(target==moment(one,[1,2,3])+correction)
        test(correction!=0)
print('including score cuts PASS',checks)
