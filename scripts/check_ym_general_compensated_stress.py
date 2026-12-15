"""Exact finite algebra checks for PM17–18, not a physical gap test."""
import sympy as S
from itertools import product
from random import Random

rng = Random(408)
checks = 0

def ck(condition):
    global checks
    assert condition
    checks += 1

def inner(A, B):
    return S.simplify(S.re(S.trace(A.conjugate().T * B)) / A.rows)

def embed(A, trivial):
    return S.diag(A, 1) if trivial else A

def lie_basis(n, trivial):
    out = []
    for i in range(n):
        for j in range(i+1,n):
            a,b = S.zeros(n), S.zeros(n)
            a[i,j],a[j,i] = 1,-1
            b[i,j],b[j,i] = S.I,S.I
            out.extend([a,b])
    for k in range(1,n):
        out.append(S.diag(*([S.I]*k+[-k*S.I]+[0]*(n-k-1))))
    return [S.diag(a,0) if trivial else a for a in out]

def group_element(n,trivial):
    A=S.eye(n)
    for _ in range(3):
        i,j=rng.sample(range(n),2)
        t=S.Rational(rng.randint(-3,3),rng.randint(1,4))
        c,d=(1-t*t)/(1+t*t),2*t/(1+t*t)
        v=d*rng.choice([1,S.I,-S.I])
        B=S.eye(n)
        B[i,i]=B[j,j]=c
        B[i,j],B[j,i]=v,-S.conjugate(v)
        A=A*B
    return embed(A,trivial)

for n,trivial in product([2,3],[False,True]):
    basis=lie_basis(n,trivial)
    size=n+int(trivial)
    I=S.eye(size)
    norms=[inner(a,a) for a in basis]
    for i,a in enumerate(basis):
        for j,b in enumerate(basis):
            if i!=j: ck(inner(a,b)==0)
    T=-sum((a*a/u for a,u in zip(basis,norms)),S.zeros(size))
    lam=max(T[i,i] for i in range(size))
    dim=len(basis)
    ck(inner(I,T)==dim)
    for _ in range(12):
        staples=[group_element(n,trivial) for k in range(6)]
        s,beta=S.Rational(rng.randint(1,10),3),S.Rational(rng.randint(1,10),2)
        weights=[s]*4+[beta]*2
        B=sum(weights)
        r=sum((c*v for c,v in zip(weights,staples)),S.zeros(size))
        z=inner(I,r); X=B-z
        tang=sum((inner(a,r)/u*a for a,u in zip(basis,norms)),S.zeros(size))
        normal=r-z*I-tang
        P=sum(weights[i]*weights[j]*(1-inner(staples[i],staples[j])) for i in range(6) for j in range(i+1,6))
        Q0=X*X+2*P+inner(normal,normal)
        force=inner(tang,tang)
        Z=sum(c*inner(T,I-v) for c,v in zip(weights,staples))
        Q=Q0+lam*X-Z
        h=force-dim*B+Z
        ck(inner(I,normal)==0)
        ck(Q0==2*B*X-force)
        ck(0<=Z<=lam*X)
        ck(0<=Q<=(2*B+lam)*X)
        ck(Q+h+dim*B==(2*B+lam)*X)
        ck(all((v.conjugate().T*v-I).applyfunc(S.simplify)==S.zeros(size) for v in staples))
        if n==2 and not trivial: ck(inner(normal,normal)==0)

# All plaquette incidence, actual periodic 4D graph (nonaliased side 3).
N=3
u=[S.Rational(2),S.Rational(-3,2),S.Rational(1,7)]
def step(x,i):
    y=list(x); y[i]=(y[i]+1)%N; return tuple(y)
def a(x,i):
    return u[x[0]] if i else -(u[x[0]]+u[(x[0]+1)%N])/2
for x in product(range(N),repeat=4):
    for i in range(4):
        for j in range(i+1,4):
            incidence=a(x,i)+a(step(x,i),j)+a(step(x,j),i)+a(x,j)
            ck(incidence==(0 if i==0 else 4*u[x[0]]))

# Distinct Casimir components, moving marks, both sign orientations.
f,g,lf,lg,wf,wg,s=S.symbols('f g lf lg wf wg s', real=True, nonzero=True)
contact=-(wf*lf+wg*lg)*f*g/(4*s)
move=wf*lf*f*g/(4*s)+wg*lg*g*f/(4*s)
ck(S.simplify(contact+move)==0)
print(f'{checks} exact assertions PASS')
