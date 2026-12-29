"""Generated-column mixed exterior response: finite exact chain controls.
Not a continuous Wilson integration or a physical gap proof.
"""
from fractions import Fraction as F
from itertools import product
from math import log


def check():
    count=0;cross=0;maxratio=0.
    for M in (6,8):
        histories=list(product(range(2),repeat=M))
        for rho in (F(1,5),F(1,2),F(3,4)):
            for twist in (0,1):
                for seed in range(4):
                    w=[(F(1+((seed+t)%5),3),F(1+((2*seed+3*t)%5),3)) for t in range(M)]
                    raw=[]
                    for x in histories:
                        p=F(1)
                        for t in range(M):
                            y=x[(t+1)%M]^(twist if t==M-1 else 0)
                            p*=w[t][x[t]]*(1+rho if x[t]==y else 1-rho)/2
                        raw.append(p)
                    for t in range(2,M-1):
                        # A depends on one edge, B on a disjoint site. Both arcs retained.
                        d=min(t-1,M-t)
                        A=[F(1 if x[0]==x[1] else -1) for x in histories]
                        B=[F(1-2*x[t]) for x in histories]
                        z=sum(raw);EA=sum(p*a for p,a in zip(raw,A))/z;EB=sum(p*b for p,b in zip(raw,B))/z
                        cov=sum(p*a*b for p,a,b in zip(raw,A,B))/z-EA*EB
                        assert abs(cov)<=4*rho**d;count+=1
                        # Site-only finite log perturbations preserve the original crossed-ratio coefficient.
                        WA=[F(2) if x[0] else F(1,2) for x in histories]
                        WB=[F(3,2) if x[t] else F(2,3) for x in histories]
                        z10=sum(p*a for p,a in zip(raw,WA));z01=sum(p*b for p,b in zip(raw,WB))
                        z11=sum(p*a*b for p,a,b in zip(raw,WA,WB))
                        response=abs(log(float(z11*z/(z10*z01))))
                        cap=4*log(2)*log(1.5)*float(rho**min(t,M-t))
                        assert response<=cap+1e-12;cross+=1
                        maxratio=max(maxratio,response/cap)
    print('PASS exact rational separated edge/site covariances:',count)
    print('PASS finite log-partition cross-response checks:',cross)
    print('maximum observed response / analytic bound:',maxratio)


if __name__=='__main__':check()
