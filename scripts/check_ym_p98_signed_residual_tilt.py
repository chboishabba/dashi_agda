"""Exact finite controls of full signed residual reweighting; not Wilson integration."""
from fractions import Fraction as Q
from itertools import product, combinations


def check():
    n=0
    for m in range(1,5):
        states=list(product((-1,1),repeat=m))
        for seed in range(1,9):
            p=[Q(1+(sum((i+seed)*x for i,x in enumerate(s))**2)%17) for s in states]
            den=sum(p);p=[x/den for x in p]
            # Positive rational weights on both sides of 1, with correlated source.
            local=[[Q(8+((seed+3*i+2*s[i]+sum(s))%7),11) for i in range(m)] for s in states]
            W=[]
            for a in local:
                w=Q(1)
                for x in a:w*=x
                W.append(w)
            Z=sum(x*y for x,y in zip(p,W));Z2=sum(x*y*y for x,y in zip(p,W));rho=[w/Z for w in W]
            # All-set expansion before global normalization.
            for power in (1,2):
                lhs=sum(q*w**power for q,w in zip(p,W));rhs=Q(0);absbound=Q(0)
                for k in range(m+1):
                    for I in combinations(range(m),k):
                        for q,a in zip(p,local):
                            v=Q(1)
                            for i in I:v*=a[i]**power-1
                            rhs+=q*v;absbound+=q*abs(v)
                assert lhs==rhs and lhs<=absbound;n+=2
            for mask in (0,1,3,5,7,11,(1<<len(states))-1):
                E=[i for i in range(len(states)) if mask>>i&1]
                old=sum((p[i] for i in E),Q(0));new=sum((p[i]*rho[i] for i in E),Q(0))
                assert new*new<=old*Z2/Z**2;n+=1
                # Product of arbitrary nonnegative local jet magnitudes.
                for k in range(m+1):
                    for I in combinations(range(m),k):
                        f=[]
                        for s in states:
                            a=Q(1)
                            for i in I:a*=Q(2+s[i],7)
                            f.append(a)
                        v=sum(p[i]*rho[i]*f[i] for i in E)
                        assert v*v<=Z2/Z**2*sum(p[i]*f[i]**2 for i in E);n+=1
    # Skeleton count, exact physical scaling a=1/(b*d), fixed root count.
    for b in (2,4,8,16,32,64):
        for d in (3,4,5):
            V=(b*d)**4;N=(4*b-7)*d**4;a=Q(1,b*d)
            assert Q(N,V)<=Q(4,b**3);n+=1
            assert a*N<=4*d**3;n+=1
    # Negative control: small per-site signed tilt need not make full laws close.
    # Exact product likelihood L2 ratio for biased independent fair coins.
    for b in (2,4,8,16):
        eps=Q(1,b);M=b*b*b
        ratio=(1+eps*eps)**M
        assert ratio>=1+M*eps*eps;n+=1
    print('PASS',n,'exact rational controls; no continuous Wilson or physical gap test')
if __name__=='__main__':check()
