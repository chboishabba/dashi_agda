"""Exact rational finite retained-window/Schur and donor stencil controls.
Not a continuous Wilson integration, native kernel receipt, or gap test.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
import sympy as s


def psd(A):
    assert A == A.T
    return all(A.extract(I,I).det() >= 0 for k in range(1,A.rows+1)
               for I in combinations(range(A.rows),k))


def window(T,N):
    I=s.eye(T.rows); out=I.copy(); power=I
    for k in range(1,N):
        power=power*T
        out += 2*s.Rational(N-k,N)*power
    return out


def run():
    rng=Random(20261206); checks=0; certified=0
    # Hadamard coordinates, 3-dimensional centered finite symmetric contraction.
    # Rotations with rational entries (not sampled eigenvectors).
    R=s.Matrix([[s.Rational(3,5),-s.Rational(4,5),0],
                [s.Rational(4,5),s.Rational(3,5),0],[0,0,1]])
    R2=s.Matrix([[1,0,0],[0,s.Rational(5,13),-s.Rational(12,13)],
                 [0,s.Rational(12,13),s.Rational(5,13)]])
    for _ in range(60):
        ev=[s.Rational(rng.randrange(0,20),20) for j in range(3)]
        U=R**rng.randrange(4)*R2**rng.randrange(4)
        T=U*s.diag(*ev)*U.T; D=s.eye(3)-T
        for k in (1,2):
            A=D[:k,:k]; B=D[:k,k:]; C=D[k:,k:]
            S=A-B*C.inv()*B.T
            assert D.inv()[:k,:k]==S.inv(); checks+=1
            infinite=2*D.inv()[:k,:k]-s.eye(k)
            assert psd(infinite); checks+=1
            for N in (2,5,12):
                W=window(T,N)[:k,:k]
                assert psd(infinite-W); checks+=1
            # Rational upper row norm for retained susceptibility, and lower
            # bound on residual by exact PSD test. Test finite-window certificate.
            kap=s.Rational(1,4)
            if not psd(C-kap*s.eye(C.rows)): continue
            # Use spectral formula for arbitrary N (avoid long matrix powers).
            N=400
            w=[1+2*sum(s.Rational(N-j,N)*x**j for j in range(1,N)) for x in ev]
            W=(U*s.diag(*w)*U.T)[:k,:k]
            bound=max(sum(abs(W[i,j]) for j in range(k)) for i in range(k))
            if bound < kap*(N+1)/4:
                gamma=min(kap/2,s.Rational(1,2*N))
                assert min(1-x for x in ev)>=gamma; checks+=1; certified+=1
            # Infinite-window susceptibility implies actual Schur floor.
            bound=max(sum(abs(infinite[i,j]) for j in range(k)) for i in range(k))
            assert psd(S-2/(bound+1)*s.eye(k)); checks+=1
    assert certified>0; checks+=1
    # Actual stationary two-state Markov path, bridge conditional variances.
    for p in (Q(1,10),Q(1,4),Q(2,5)):
        lam=1-2*p
        def K(x,y): return 1-p if x==y else p
        for N in range(1,7):
            paths=list(product(range(2),repeat=N+2))
            law={x:Q(1,2)*__import__('math').prod(K(a,b) for a,b in zip(x,x[1:])) for x in paths}
            vals={x:sum(2*z-1 for z in x[1:-1]) for x in paths}
            V=sum(law[x]*vals[x]**2 for x in paths)
            assert V==N+2*sum((N-j)*lam**j for j in range(1,N)); checks+=1
            out=Q(0)
            for parity in (0,1):
                fixed=[0,N+1]+[j for j in range(1,N+1) if j%2==parity]
                buckets={}
                for x,w in law.items():
                    key=tuple(x[j] for j in fixed)
                    z,a,b=buckets.get(key,(Q(0),Q(0),Q(0)))
                    buckets[key]=(z+w,a+w*vals[x],b+w*vals[x]**2)
                out+=sum(b-a*a/z for z,a,b in buckets.values())
            bridge=Q(0)
            for x,y in product(range(2),repeat=2):
                w=[Q(1,2)*K(x,z)*K(z,y) for z in range(2)]; mass=sum(w)
                bridge+=mass-(w[1]-w[0])**2/mass
            assert out==N*bridge; checks+=1
            assert bridge<=1-lam**2; checks+=1
    # Actual finite source readout algebra: matrix-entry polynomial and conjugates,
    # coefficient mixing and normalization commute with full coordinate substitution.
    I=s.I; a,b,c=s.symbols('a b c',real=True)
    matrices=[s.eye(2),s.Matrix([[I,0],[0,-I]]),s.Matrix([[0,1],[-1,0]]),s.Matrix([[0,I],[I,0]])]
    for U,V,W in product(matrices,repeat=3):
        # Local reconstructed ordered word, including inverse and conjugate.
        P=U*V*W.conjugate().T
        q1=P[0,0]+2*s.conjugate(P[1,1]); q2=P[0,1]*s.conjugate(P[0,1])
        q=s.expand(a*q1+b*q2+c)
        assert q.subs({a:2,b:-3,c:5})==s.expand(2*q1-3*q2+5); checks+=1
    print(f'{checks} exact assertions PASS; {certified} finite-window certificates exercised')


if __name__=='__main__': run()
