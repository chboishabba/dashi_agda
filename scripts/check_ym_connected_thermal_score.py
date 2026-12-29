"""TG77 exact finite transfer and shared-history curvature checks.
Not continuous Wilson integration or a continuum mass-gap test.
"""
import sympy as S
import random

n = 0

def check(v):
    global n
    assert bool(v)
    n += 1

# Sharp globally bounded prefactor, and exact square-root-likelihood norm.
u = S.symbols('u', real=True)
check(S.expand(S.Rational(27,256)-u**3*(1-u)-(u-S.Rational(3,4))**2*(u**2+u/2+S.Rational(3,16))) == 0)

# Strictly positive real symmetric PSD transfers with exact Perron data.
# Hadamard eigenbasis, or a nonuniform strictly positive vacuum column.
U = S.Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])/2
# Use a Householder map from the first basis vector to a positive rational unit vector.
h = S.Matrix([S.Rational(3,5)]+[S.Rational(2,5)]*4)
a = S.eye(5)[:,0]-h
U2 = S.eye(5)-2*a*a.T/a.dot(a)
check(U2.T*U2 == S.eye(5)); check(U2[:,0] == h)

rng = random.Random(369)
for rep in range(48):
    O = U if rep % 2 == 0 else U2
    d = O.rows
    if rep % 3 == 0:
        base = S.Rational(rng.randint(20,98),100)
        r = [S.Integer(1)] + [base+(1-base)*S.Rational(rng.randint(0,4),100) for _ in range(d-1)]
    else:
        r = [S.Integer(1)] + [S.Rational(rng.randint(1,7),100) for _ in range(d-1)]
    r[1:] = sorted(r[1:], reverse=True)
    P = O*S.diag(*r)*O.T
    check(all(v>0 for v in P)); check(P*O[:,0] == O[:,0])
    B = S.diag(*[rng.randint(-5,5) for _ in range(d)])
    b0 = (O[:,0].T*B*O[:,0])[0]
    X = B-b0*S.eye(d)
    Xh = O.T*X*O
    powers = [P**j for j in range(17)]
    c0 = lambda k: sum(r[j]**k*Xh[0,j]**2 for j in range(1,d))
    cv = sum((1+r[j])/(1-r[j])*Xh[0,j]**2 for j in range(1,d))
    for T in (4,6,8):
        l=T//2; H=powers[l]; H3=powers[3*l]; Q0=O[:,0]*O[:,0].T
        Z=S.trace(powers[T]); Z2=S.trace(powers[2*T]); Z3=sum(z**(3*T) for z in r)
        D=Z-1; pur=Z2/Z**2
        J=H.multiply_elementwise(H)/Z
        g0=Z*Q0.multiply_elementwise(H.applyfunc(lambda t:1/t))
        rho=Z/Z2*H3.multiply_elementwise(H.applyfunc(lambda t:1/t))
        def E(A):return sum(J.multiply_elementwise(A))
        ones=S.ones(d)
        check(E(ones)==1);check(E(g0)==1);check(E(rho)==1)
        check(E((ones-g0).applyfunc(lambda t:t*t))==D)
        chi=E((ones-rho).applyfunc(lambda t:t*t))
        check(chi==Z*Z3/Z2**2-1);check(chi>=0)
        check(pur*(1+chi)**2<=1)
        check(pur**2*chi<=S.Rational(27,256))
        mt=S.trace(powers[T]*B)/Z; ml=S.trace(powers[2*T]*B)/Z2
        Bt=B-mt*S.eye(d); Bl=B-ml*S.eye(d)
        Ct=lambda k:S.trace(powers[T-k]*Bt*powers[k]*Bt)/Z
        Cl=lambda k:S.trace(powers[2*T-k]*Bl*powers[k]*Bl)/Z2
        ct=sum(Ct(k) for k in range(T)); cl=sum(Cl(k) for k in range(2*T))
        Hvac=S.zeros(d); Hlong=S.zeros(d)
        Y=B-ml*S.eye(d)
        for k in range(l+1):
            w=1 if k in (0,l) else 2
            A=(X*powers[k]*X*powers[l-k]).multiply_elementwise(H.applyfunc(lambda t:1/t))
            A2=(Y*powers[k]*Y*powers[l-k]).multiply_elementwise(H.applyfunc(lambda t:1/t))
            # The first score lives on the retained left endpoint.
            mean=(powers[k]*X*powers[l-k]).multiply_elementwise(H.applyfunc(lambda t:1/t))
            check(A==X*mean)
            check(E(A)==S.trace(powers[T-k]*X*powers[k]*X)/Z)
            check(E(g0.multiply_elementwise(A))==c0(k))
            check(E(rho.multiply_elementwise(A2))==S.trace(powers[2*T-k]*Y*powers[k]*Y)/Z2)
            Hvac+=w*A;Hlong+=w*A2
        Rv=sum(r[j]**l*(1+r[j])/(1-r[j])*Xh[0,j]**2 for j in range(1,d))
        Rl=Cl(l)+2*sum(Cl(k) for k in range(l+1,T))+Cl(T)
        check(Rv>=0);check(Rl>=0)
        Sv=T*(mt-b0); Svp=T*(ct-cv)
        check(Svp+Sv**2==T*(E((ones-g0).multiply_elementwise(Hvac))-Rv))
        psi1=2*T*(mt-ml);psi2=2*T*(ct-cl)
        check(psi2+psi1**2/2==2*T*(E((ones-rho).multiply_elementwise(Hlong))-Rl))
        delta2=pur*(psi2-psi1**2)
        check(delta2==2*T*pur*(E((ones-rho).multiply_elementwise(Hlong))-Rl)-S.Rational(3,2)*pur*psi1**2)
        # Independent spectral divided difference, including repeated eigenvalues.
        p=[z**T/Z for z in r]; eps=1-p[0]; omega=[z**T/D for z in r[1:]]
        b=O.T*B*O; be=sum(omega[j-1]*b[j,j] for j in range(1,d))
        ev=T*sum(omega[j-1]*(b[j,j]-be)**2 for j in range(1,d))
        vv=sum((1+omega[j-1])*(1+r[j])/(1-r[j])*b[0,j]**2 for j in range(1,d))
        for i in range(1,d):
            for j in range(i+1,d):
                a0,a1=r[i],r[j]; w0,w1=omega[i-1],omega[j-1]
                k=(a0+a1)*sum(a0**(T-1-m)*a1**m for m in range(T))/D
                check(k>=0);check(k<=T*(w0+w1))
                ev+=k*b[i,j]**2
        ld2=T*(ev-vv)
        check(Svp==eps*ld2+eps*(1-eps)*T**2*(be-b0)**2)
        # Whole signed score on a partial retained inventory: sum endpoints
        # in fixed groups, not a product of conditional means.
        for parity in (0,1):
            cells=[(i,j) for i in range(d) for j in range(d) if (i+j)%2==parity]
            m=sum(J[i,j] for i,j in cells)
            for L,F in [(ones-g0,Hvac),(ones-rho,Hlong)]:
                el=sum(J[i,j]*L[i,j] for i,j in cells)/m
                ef=sum(J[i,j]*F[i,j] for i,j in cells)/m
                cov=sum(J[i,j]*(L[i,j]-el)*(F[i,j]-ef) for i,j in cells)/m
                check(sum(J[i,j]*L[i,j]*F[i,j] for i,j in cells)==m*(el*ef+cov))
print(f'{n} exact checks PASS')
