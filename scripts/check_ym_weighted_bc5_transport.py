from fractions import Fraction as Q
from itertools import product
import sympy as s
from pathlib import Path
import hashlib

checks=0
def check(v):
    global checks
    assert bool(v)
    checks+=1

def norm2(x): return (x.T*x)[0]
def dot(x,y): return (x.T*y)[0]
def gram(X): return X.T*X

# Exact finite conditional score regression in nonuniform fibres.  The
# conditional metric is kept, including rank-deficient score inventories.
for seed in range(1,25):
    n=6
    w=s.Matrix([s.Rational(1+(i*i+seed*i)%11) for i in range(n)])
    w=w/sum(w); W=s.diag(*w); one=s.ones(n,1)
    center=lambda x:x-one*(w.T*x)[0]
    a=center(s.Matrix([(i*seed+i*i)%7 for i in range(n)]))
    b=(2*a if seed%4==0 else center(s.Matrix([(i**3+seed*i)%13 for i in range(n)])))
    if seed%6==0:a=s.zeros(n,1)
    A=a.row_join(b); G=A.T*W*A; Gp=G.pinv(); P=A*Gp*A.T*W
    check(P*P==P); check(P.T*W==W*P); check(P*A==A); check(P*one==s.zeros(n,1))
    z=[center(s.Matrix([(i**2+seed*j*i+j)%17 for i in range(n)])) for j in (2,5)]
    for x in z:
        c=A.T*W*x; px=P*x; dx=x-px
        check(G*Gp*c==c); check(A.T*W*dx==s.zeros(2,1)); check((px.T*W*px)[0]==(c.T*Gp*c)[0]);check((x.T*W*x)[0]==(px.T*W*px+dx.T*W*dx)[0])
        check((c.T*Gp*c)[0]<=(x.T*W*x)[0])
    check((z[0].T*W*z[1])[0]==((P*z[0]).T*W*(P*z[1])+(z[0]-P*z[0]).T*W*(z[1]-P*z[1]))[0])
    # Different retained sigma fields, all original weights positive.
    for labels in [(0,0,1,1,2,2),(0,1,0,1,0,1),(0,)*n,tuple(range(n))]:
        B=s.Matrix(n,n,lambda i,j:w[j]/sum(w[k] for k in range(n) if labels[k]==labels[i]) if labels[i]==labels[j] else 0)
        check(B*B==B);check(B.T*W==W*B)
        for x in z:
            for y in [a,b]:
                detail=((x-B*x).T*W*(y-B*y))[0]
                check((x.T*W*y)[0]==((B*x).T*W*(B*y))[0]+detail)
                check(detail**2<=((x-B*x).T*W*(x-B*x))[0]*((y-B*y).T*W*(y-B*y))[0])

# Bounded physical left/right contrast multiplier on the exact spectral
# pair coordinates, including the identical-eigenvalue null directions.
for seed in range(1,17):
    lam=[s.Rational(1),s.Rational(seed+1,seed+3),s.Rational(1,seed+4)]
    for b in (2,4):
        for u,v in ((0,0),(1,2)):
            pairs=list(product(range(3),repeat=2)); L=s.diag(*[lam[i]**b for i,j in pairs]); R=s.diag(*[lam[j]**b for i,j in pairs]); C=(L-R)*(L+R).inv()
            H=s.Matrix(3,3,lambda i,j:s.Rational((i+j+seed)*(i*j+1)%7-3))
            X=s.Matrix([lam[i]**(u+b//2)*lam[j]**(v+b//2)*(lam[j]**b-lam[i]**b)*H[i,j] for i,j in pairs])
            Y=s.Matrix([lam[i]**u*lam[j]**v*(lam[j]**b-lam[i]**b)**2*H[i,j] for i,j in pairs])
            D=norm2(X); E=norm2(Y)
            if not D: continue
            t=norm2(C*X)/D
            check(0<=t<1); check(E/D>=4*t/(1-t)); check(E/D==sum(X[k]**2*4*C[k,k]**2/(1-C[k,k]**2) for k in range(9))/D)
            for z in [s.ones(9,1),s.Matrix([i-seed for i in range(9)]),X,(L+R).inv()*C*X]:
                if norm2((L+R)*z)==0:continue
                cert=dot(z,(L-R)*X)**2/(D*norm2((L+R)*z))
                check(cert<=t); check(E/D>=4*cert/(1-cert))
            # Arbitrary orthogonal projections (not necessarily commuting).
            for p in [s.diag(*[int(i%2==0) for i in range(9)]),s.ones(9,9)/9]:
                x=X; M=C*C; q=s.eye(9)-p
                check(norm2(C*x)==norm2(C*p*x)+norm2(C*q*x)+2*dot(p*x,M*q*x))
                check(p*M*q==(p*M-M*p)*q)
                check(norm2(p*C*x)<=norm2(C*x))
                check(norm2(p*C*x)==norm2(p*C*p*x+p*C*q*x))

# Full support and exact lumpability can coexist with physical soft modes.
# Tensor product of two reversible two-state chains; retained first bit.
for n in (2,4,8,16,32):
    l=1-s.Rational(1,n*n); A=s.Matrix([[(1+l)/2,(1-l)/2],[(1-l)/2,(1+l)/2]])
    B=s.Matrix([[s.Rational(3,4),s.Rational(1,4)],[s.Rational(1,4),s.Rational(3,4)]])
    K=s.kronecker_product(A,B); P=s.kronecker_product(s.eye(2),s.ones(2,2)/2)
    check(P*K==K*P); check(all(v>0 for v in K)); check(K*s.ones(4,1)==s.ones(4,1))
    slow=s.Matrix([1,1,-1,-1]);check(P*slow==slow);check(K*slow==l*slow)
    ratio=(1-l**(2*n))**2/l**(2*n);check(ratio<=s.Rational(16,n*n))

print(f'{checks} exact rational assertions PASS')
b=Path(__file__).read_bytes();print('git blob',hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest())
