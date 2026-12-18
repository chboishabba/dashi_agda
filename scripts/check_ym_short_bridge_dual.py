"""TG118: exact finite transfer and conditional bridge dual checks."""
from itertools import product
import sympy as S
from pathlib import Path
import hashlib
N=0
def ck(v):
    global N
    assert bool(v)
    N+=1
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def norm(a): return dot(a,a)
def flat(a): return S.Matrix(list(a))
def had(a,b): return a.multiply_elementwise(b)
# Symmetric positive definite, strictly positive, nonproduct two-spin transfers.
for seed in range(1,7):
    B=S.Matrix(4,4,lambda i,j:1+(i*j+(i+j)*seed+i*i+j*j)%5)
    K=(B.T*B+S.eye(4)*(seed+1))/(100+seed)
    H=S.diag(1,-1,2,-2)
    for b,l,r in [(2,0,0),(2,1,0),(4,0,1)]:
        T=l+2*b+r; s=T-b; i=l+b//2
        Kb=K**b; Kt=K**T; Ks=K**s; Z=S.trace(K**(2*T))
        Z0=K**i*H*K**(s-i)
        X=Z0*Kb-Kb*Z0; Y=K**l*(Kb**2*H+H*Kb**2-2*Kb*H*Kb)*K**r
        D=norm(X); E=norm(Y); ck(D>0); ck(E>0)
        U=Kb*Z0+Z0*Kb; base=D/norm(U); ck(0<base<1); ck(E/D>=4*base/(1-base))
        # One common full bridge metric, with its unequal complementary arc.
        F=Z0.applyfunc(lambda t:t) # actual shortened conditional mark
        f=S.Matrix(4,4,lambda a,c:F[a,c]/Ks[a,c])
        for a,c in product(range(4),repeat=2):
            p=sum(Kb[a,k]*Ks[k,c] for k in range(4))/Kt[a,c]
            q=sum(Ks[a,k]*Kb[k,c] for k in range(4))/Kt[a,c]
            ck(p==q==1)
            left=sum(Kb[a,k]*Ks[k,c]*f[k,c] for k in range(4))/Kt[a,c]
            right=sum(Ks[a,k]*Kb[k,c]*f[a,k] for k in range(4))/Kt[a,c]
            ck(left==(Kb*Z0)[a,c]/Kt[a,c]);ck(right==(Z0*Kb)[a,c]/Kt[a,c])
        # Source score proxies: normalized logarithmic derivative of shortened
        # kernel under a genuine positive symmetric one-step tilt K_t=K+t I.
        dKs=s*K**(s-1)
        score=S.Matrix(4,4,lambda a,c:dKs[a,c]/Ks[a,c])
        dF=i*K**(i-1)*H*K**(s-i)+(s-i)*K**i*H*K**(s-i-1)
        df=S.Matrix(4,4,lambda a,c:(dF[a,c]-f[a,c]*dKs[a,c])/Ks[a,c])
        features=[S.ones(4),f,score,df,2*f]
        tests=[had(Ks,g) for g in features]
        sums=[Kb*z+z*Kb for z in tests]; diffs=[z*Kb-Kb*z for z in tests]
        G=S.Matrix(len(tests),len(tests),lambda a,c:dot(sums[a],sums[c])); h=S.Matrix([dot(d,X) for d in diffs]); Gp=G.pinv()
        ck(G*Gp*h==h); ck(G*Gp*G==G)
        cert=(h.T*Gp*h)[0]/D; ck(cert>=base);ck(cert<1);ck(E/D>=4*cert/(1-cert))
        z=sum((tests[k]*(Gp*h)[k] for k in range(len(tests))),S.zeros(4))
        ck(dot(z*Kb-Kb*z,X)**2==cert*D*norm(Kb*z+z*Kb))
        # Every nested dictionary has monotone certificates; singular duplicates harmless.
        last=0
        for n in range(1,len(tests)+1):
            g=G[:n,:n]; h0=h[:n,:]; c0=(h0.T*g.pinv()*h0)[0]/D
            ck(c0>=last);last=c0
        ck(last==cert)
# Pure slow transfer, exact test from H attains C^2 and vanishes physically.
for n in (2,4,8,16,32,64):
    lam=1-S.Rational(1,n*n); b=2*n; a=lam**b
    cert=((1-a)/(1+a))**2; ratio=(1-a)**2/a
    ck(4*cert/(1-cert)==ratio);ck(ratio<=S.Rational(16,n*n));ck(cert<=S.Rational(4,n*n))
print(f'{N} exact rational assertions PASS')
b=Path(__file__).read_bytes();print('git blob',hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest())
