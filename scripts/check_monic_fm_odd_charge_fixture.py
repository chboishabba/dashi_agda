"""Exact finite model of the cutoff charge; not the original FM producer."""
from itertools import product

def check():
    count=failures=0
    for M in (5,25,125):
        for h in (5,25,125):
            if h>M:continue
            c=M//h;half=pow(2,-1,M)
            # High C^1=(x,z), d(y)=z. tau(x,z)=(-x,z+a*x);
            # tau(y)=y. L(x)=(x,0), A(x)=a*x*z.
            for a,x in product(range(h),repeat=2):
                m=(x,-a*x*pow(2,-1,h)%h)
                u=c*m[1]%M
                assert ((-m[0])%h,(m[1]+a*m[0])%h)==tuple(-v%h for v in m)
                assert (c*x%M,u)==tuple(c*v%M for v in m)
                charge=a*x%h
                ox=x%h;ou=(-c*charge*half)%M
                assert (c*ox%M,ou)==tuple(c*v%M for v in m)
                if (c*x%M,0)!=tuple(c*v%M for v in m):failures+=1
                count+=3
    print('PASS',count,'finite cutoff-charge assertions;',failures,'naive odd projections fail')
if __name__=='__main__':check()
