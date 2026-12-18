from fractions import Fraction as F
from math import factorial

def bracket(x):
    y=x/32
    s=sum((y**k/factorial(k) for k in range(16)),F(0))
    err=abs(y)**16*F(17,16*factorial(16))
    def floor(z,n): return F(z.numerator*10**n//z.denominator,10**n)
    p=floor(s-err,20); q=floor(s+err,20)+F(1,10**20)
    l=floor(p**32,10); u=floor(q**32,10)+F(1,10**10)
    assert 0<=p<=s-err and s+err<=q and l<=p**32<=q**32<=u
    def dec(a,n): return f'{a.numerator*10**n//a.denominator//10**n}.{a.numerator*10**n//a.denominator%10**n:0{n}d}'
    print(x,dec(p,20),dec(q,20),dec(l,10),dec(u,10))
    return l,u
bounds={s:bracket(F(s)) for s in ['.69314718','.69314719','.22314355','.22314356','.54508','1']}
assert bounds['.69314718'][1]<2<bounds['.69314719'][0]
assert bounds['.22314355'][1]<F(5,4)<bounds['.22314356'][0]
assert (1+1/F('.69314718'))*F('.22314356')<F('.54508')
assert bounds['.54508'][1]<F('1.7248')
assert bounds['1'][1]<F('2.718282')
assert (1+F('1.7248'))/2<F('1.363')
assert F('2.718282')/F('.22314355')+F('.22314356')/2<F('12.294')
assert 4+5*F('1.7248')<=F('12.624')
assert 4*F('.22314356')<F('.893')
assert F(7,10)*F(33,32)*F(20,19)**2<F(4,5)
assert 4*F('.69314718')>2
count=0
for x in range(2,17):
    for n in range(2*x):
        if n!=x:
            assert (n>x and 16*(n-x)**2>=x) or (n<x and 25*(x-n)**2>=x)
            count+=1
print('PASS 6 exponential brackets, 11 rational comparisons,',count,'integer exclusions')
