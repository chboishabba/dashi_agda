"""Classical CRT, Smith determinants, Gram/Schur, and LTE.
DASHI whole-programme reference: finite retained-fibre acquisition, not uniform slopes.
"""
from itertools import combinations, product
from math import gcd, prod
import random
import sympy as S
from sympy.matrices.normalforms import hermite_normal_form


def divisor(A, r):
    if not r: return 1
    return gcd(*(int(A.extract(i,j).det()) for i in combinations(range(A.rows),r)
                 for j in combinations(range(A.cols),r)))


def check_divisors():
    rng=random.Random(369); n=0
    for r in (1,2,3):
        for s in (1,2):
            for trial in range(12):
                d=r+s+1; U=S.eye(d)
                for _ in range(10):
                    i,j=rng.sample(range(d),2); U[i,:]=U[i,:]+rng.choice([-2,-1,1,2])*U[j,:]
                A=S.diag(*[rng.randint(1,5) for _ in range(r)])*U[:r,:]
                K=U.inv()[:,r:]
                B=S.Matrix(s,d,lambda i,j:rng.randint(-4,4)); C=B*K
                if C.rank()!=s: continue
                assert A*K==S.zeros(r,d-r)
                assert divisor(A.col_join(B),r+s)==divisor(A,r)*divisor(C,s)
                H=hermite_normal_form(C)
                assert abs(H.det())==divisor(C,s)
                # Continuous fibre Gram cost in original Euclidean metric.
                G=K.T*K; T=C*G.inv()*C.T; y=S.ones(s,1)
                x=K*G.inv()*C.T*T.inv()*y
                assert A*x==S.zeros(r,1) and B*x==y
                assert (x.T*x)[0]==(y.T*T.inv()*y)[0]
                n+=1
    return n


def check_crt():
    # x=(y,z,w), retained output y; two independent local congruences.
    # z+2w=y mod 4; 2z+w=2y mod 9. Generalize to random finite linear constraints.
    rng=random.Random(963); cases=0; exact=0
    for _ in range(48):
        y=rng.randrange(-5,6); u,v,a,b,c,d=[rng.randrange(-5,6) for _ in range(6)]
        moduli=(4,9); rows=((u,v,a),(b,c,d)); residues=[]
        for m,(i,j,k) in zip(moduli,rows):
            residues.append([(z,w) for z,w in product(range(m),repeat=2) if (i*z+j*w-k*y)%m==0])
        global_solutions=[(z,w) for z,w in product(range(36),repeat=2)
                          if all((i*z+j*w-k*y)%m==0 for m,(i,j,k) in zip(moduli,rows))]
        assert len(global_solutions)==prod(map(len,residues))
        if all(residues):
            (z1,w1),(z2,w2)=[L[0] for L in residues]
            def crt(a,b):
                x=(a+4*((b-a)*pow(4,-1,9)%9))%36
                return x-36 if x>18 else x
            z,w=crt(z1,z2),crt(w1,w2)
            assert max(abs(z),abs(w))<=18
            assert all((i*z+j*w-k*y)%m==0 for m,(i,j,k) in zip(moduli,rows))
            exact+=1
        cases+=1
    return cases,exact


def check_recurrence():
    # u_n=2^n-3 has no nonnegative integer zero but an entire 5-adic lifting branch.
    k=0; records=[]
    for N in range(1,17):
        if N>1:
            step=5**(N-2); candidates=[k+j*step for j in range(5)]
            hits=[t for t in candidates if (8*pow(16,t,5**N)-3)%5**N==0]
            assert len(hits)==1; k=hits[0]
        assert (8*pow(16,k,5**N)-3)%5**N==0
        records.append((N,k))
    assert all((2**n-3)!=0 for n in range(100)) # exact parity proof in text
    return records

if __name__=='__main__':
    print('SymPy',S.__version__,'determinantal/Gram cases',check_divisors())
    print('CRT finite fibre cases, compatible',check_crt())
    print('5-adic zero branch',check_recurrence())
