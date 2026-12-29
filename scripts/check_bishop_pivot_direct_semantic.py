"""JMD/DASHI independent finite rational replay of the root-free proof.
No use of a real sqrt or Agda kernel. Vendor sample and precision formulas.
"""
from fractions import Fraction as Q
from math import isqrt
from itertools import product
from check_bishop_pivot_regular_root import root_approx


def floor_bracket(q,m):
    q=max(Q(0),q);k=isqrt(q.numerator*m*m//q.denominator)
    assert k*k*q.denominator<=q.numerator*m*m<(k+1)**2*q.denominator
    return Q(k,m)

def fixture(d,kind):
    def f(n):
        assert n>0
        if kind==0:return d+Q((-1)**n,n)
        if kind==1:return d-Q(1,n)
        return d+Q(1,n)
    return f

def main():
    oracles=[(fixture(d,k),d>=0,d>=Q(1,4)) for d,k in product(map(Q,(-3,0,Q(1,100000),Q(1,4),Q(1,2),1,19)),range(3))]
    oracles.append((lambda n:Q(isqrt(n*n//2),n),True,True))
    brackets=directed=regular=semantic=pivots=0
    for seq,nonneg,pivot in oracles:
        vals={}
        for n in range(1,41):
            m=8*n;u=Q(1,m);raw=seq(m*m);q=max(Q(0),raw);a=floor_bracket(raw,m)
            assert a==root_approx(seq,n) and a*a<=q<=(a+u)**2
            vals[n]=(a,u,raw,q);brackets+=1
        for m,n in product(vals,repeat=2):
            a,u,x,q=vals[m];b,v,y,r=vals[n]
            assert abs(x-y)<=u*u+v*v
            assert q<=r+u*u+v*v
            base=(b+v)**2+u*u+v*v;extra=2*(b+v)*(u+v)+2*u*v
            assert base+extra==(b+u+2*v)**2 and extra>=0
            assert a*a<=base and a<=b+2*u+2*v;directed+=1
            assert abs(a-b)<=Q(1,m)+Q(1,n);regular+=1
        if nonneg:
            # Exact pinned vendor K = 1 + floor(|a_1|+2).
            K=1+int(abs(root_approx(seq,1))+2)
            for n in range(1,81):
                p=2*K*n;u=Q(1,8*p);raw=seq((8*p)**2);a=root_approx(seq,p);b=seq(n);q=max(Q(0),raw)
                assert a<=K and raw>=-u*u and q<=raw+u*u
                assert abs(raw-b)<=u*u+Q(1,n)
                assert a*a<=q<=a*a+2*K*u+u*u
                margin=2*K*u+2*u*u
                assert margin<=Q(1,n) and 16*K*u==Q(1,n)
                assert abs(a*a-b)<=Q(1,n)+margin<=Q(2,n);semantic+=1
        if pivot:
            assert seq(1024)>=Q(127,512)
            assert root_approx(seq,4)>Q(1,4);pivots+=1
    print(f'PASS {brackets} integer floor brackets; {directed} root-free directed estimates; {regular} vendor regularity; {semantic} canonical K semantic square; {pivots} pivot positivity controls')
if __name__=='__main__':main()
