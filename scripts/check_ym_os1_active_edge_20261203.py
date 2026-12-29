"""Exact rational controls for rotation restoration and selected beta edges.
Not an interacting Yang-Mills continuum calculation or a kernel check.
"""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial


def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),F(0))


def rotate(p,c,s):
    return (c*p[0]-s*p[1],s*p[0]+c*p[1],p[2],p[3])


def cos_bounds(x):
    assert abs(x)<=1
    # alternating cosine series, orders 10 and 12
    lo=sum(((-1)**k*x**(2*k)/factorial(2*k) for k in range(6)),F(0))
    hi=lo+x**12/factorial(12)
    return lo,hi


def symbol(p,a):
    bounds=[cos_bounds(a*x) for x in p]
    return (2*sum((1-hi for lo,hi in bounds),F(0))/a**2,
            2*sum((1-lo for lo,hi in bounds),F(0))/a**2)


def main():
    n=0
    c,s=F(3,5),F(4,5)
    R=((c,-s,0,0),(s,c,0,0),(0,0,1,0),(0,0,0,1))
    distances=[]
    for perm,sign in product(permutations(range(4)),product((-1,1),repeat=4)):
        d=sum((R[i][j]-(sign[i] if j==perm[i] else 0))**2 for i,j in product(range(4),repeat=2))
        assert d>=F(4,5);n+=1
        distances.append(d)
    assert min(distances)==F(4,5);n+=1
    x=(F(1),F(0),F(0),F(0));y=rotate(x,c,s)
    assert dot(x,x)==dot(y,y)==1;n+=1
    assert sum(v**4 for v in x)-sum(v**4 for v in y)==F(288,625);n+=1
    for t in (F(0),F(1,3),F(1,2),F(1),F(2),F(-3,4)):
        c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
        assert c*c+s*s==1;n+=1
        for p in product((F(-1,2),F(0),F(1,2)),repeat=4):
            q=rotate(p,c,s);r2=dot(p,p)
            assert dot(q,q)==r2;n+=1
            for a in (F(1,2),F(1,4),F(1,8)):
                lo,hi=symbol(p,a);lq,hq=symbol(q,a)
                err=a*a*r2*r2/12
                assert r2-err<=lo<=hi<=r2;n+=1
                assert r2-err<=lq<=hq<=r2;n+=1
                assert max(hi-lq,hq-lo)<=err;n+=1
                for m2 in (F(1,4),F(1),F(2)):
                    assert max(1/(m2+lo)-1/(m2+hq),1/(m2+lq)-1/(m2+hi))<=err/m2**2;n+=1
    # Actual inverse coupling recurrence direction and retained floor.
    for v,beta in product((F(1),F(3),F(8)),(F(1,8),F(1,2),F(2))):
        u=v+beta;w=1/u;z=1/v
        for floor in (beta,beta/2):
            assert floor<=u-v and w<=z;n+=1
            assert floor*w*w+w<=z;n+=1
    # Finite bump certificate underlying the all-sequence positive-limit no-go.
    for M,k in product(range(1,33),range(65)):
        bump=max(M-k,0)
        assert k+bump>=M;n+=1
        assert (bump==0)==(k>=M);n+=1
    print('EXACT',n,'PASS; hypercubic obstruction, free symbol intervals, selected beta edges, finite bump controls')

if __name__=='__main__':
    main()
