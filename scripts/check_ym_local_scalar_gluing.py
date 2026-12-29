"""Exact finite comparators for anchored scalar gluing; not Wilson integration."""
import sympy as s
from itertools import product


def run():
    count = 0
    for N in (9, 11, 13):
        I = s.eye(N)
        A = s.zeros(N)
        for i in range(N):
            A[i, (i+1)%N] = A[i, (i-1)%N] = 1
        H = 3*I-A
        T = H.inv()
        K = I-T
        # The exact energy is the sum of scalar onsite and forward bond terms.
        terms = []
        for i in range(N):
            e = I[:,i]
            d = e-I[:,(i+1)%N]
            terms.append((T-I).T*e*e.T*(T-I)+T.T*d*d.T*T)
        assert sum(terms,s.zeros(N)) == K
        count += 1
        previous = None
        for R in range(N//2+1):
            G = s.zeros(N)
            for i in range(N):
                D = s.diag(*[int(min((i-j)%N,(j-i)%N)<=R) for j in range(N)])
                G += D*terms[i]*D
            assert G == G.T
            count += 1
            if R == N//2:
                assert G == K
                count += 1
            # Gauge-difference toy carrier q = discrete derivative of x.
            B = I-s.Matrix(N,N,lambda i,j:int(j==(i+1)%N))
            assert B.T*G*B*s.ones(N,1) == s.zeros(N,1)
            count += 1
            for i,j in product(range(N),repeat=2):
                # Actual scalar assembly: a mixed derivative cannot couple
                # labels that occur in no shared anchor patch.
                if min((i-j)%N,(j-i)%N)>2*R:
                    assert G[i,j]==0
                    count+=1
                assert T[i,j]>=0
                assert T[i,j] <= (s.Rational(2,3)**min((i-j)%N,(j-i)%N))
                count+=2
            # Resolvent comparison for a positive change at a remote site.
            for t in (s.Rational(0),s.Rational(1,2),s.Rational(3)):
                G1=(H+t*I).inv()
                e=I[:,R]
                delta=e*e.T/2
                G2=(H+delta+t*I).inv()
                assert G1-G2==G1*delta*G2
                assert G1[0,0]-G2[0,0]==G1[0,R]*G2[R,0]/2
                assert G1[0,0]-G2[0,0]>=0
                count+=3
    # Polynomial cutoff comparator: derivatives of the scalar, including
    # cutoff derivatives, commute; differentiating only the term need not.
    x,y=s.symbols('x y')
    for k in range(1,9):
        chi=(1-x*x-y*y)**k
        phi=x*y+y*y+2*x
        scalar=chi*phi
        assert s.expand(s.diff(scalar,x,y)-s.diff(scalar,y,x))==0
        assert s.expand(s.diff(scalar,x)-chi*s.diff(phi,x)-phi*s.diff(chi,x))==0
        assert s.expand(s.diff(chi*s.diff(phi,x),y)-s.diff(chi*s.diff(phi,y),x))!=0
        count+=3
    print(f'{count} exact assertions PASS')


if __name__ == '__main__':
    run()
