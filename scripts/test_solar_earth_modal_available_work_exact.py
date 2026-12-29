"""Exact complex port reduction and fixed-source available-work bound.
Synthetic rational fixtures only; no planetary calibration.
"""
import sympy as s
from random import Random

def run():
    rng=Random(369)
    checks=0
    for n in (3,4):
        for k in range(8):
            J=s.Matrix(n,n,lambda i,j:rng.randint(-2,2)+s.I*rng.randint(-2,2))
            H=s.diag(*[rng.randint(1,4) for i in range(n)])
            A=H+J-J.H
            L=s.diag(1,2,*([0]*(n-2)))
            M=A+L
            C=s.Matrix(n,2,lambda i,j:rng.randint(-2,2)+s.I*rng.randint(-2,2))
            Q=C*C.H
            a,b,c,d=M[:2,:2],M[:2,2:],M[2:,:2],M[2:,2:]
            S=a-b*d.inv()*c
            K=s.eye(2).row_join(-b*d.inv())
            T=(S.inv()*K).applyfunc(s.expand)
            F=M.inv()[:2,:].applyfunc(s.expand)
            assert (T-F).applyfunc(s.simplify)==s.zeros(2,n); checks+=1
            E=s.eye(2).col_join(-d.inv()*c)
            assert (S+S.H-E.H*(M+M.H)*E).applyfunc(s.simplify)==s.zeros(2); checks+=1
            X=M.inv()*C
            X=X.applyfunc(s.expand)
            z=X[:2,:]
            assert (X[2:,:]-d.inv()*(C[2:,:]-c*z)).applyfunc(s.simplify)==s.zeros(n-2,2); checks+=1
            power=s.simplify(s.trace(X.H*L*X))
            assert s.simplify(power-s.trace(L[:2,:2]*T*Q*T.H))==0; checks+=1
            natural=s.re(s.trace(X.H*C))
            assert s.simplify(natural-s.trace(X.H*H*X)-power)==0; checks+=1
            bound=s.trace(C.H*H.inv()*C)/4
            gap=X-H.inv()*C/2
            assert s.simplify(bound-power-s.trace(gap.H*H*gap))==0; checks+=1
            assert s.simplify(bound-power)>=0; checks+=1
    print(f"{checks}/{checks} exact complex controls PASS")
if __name__=="__main__":
    run()
