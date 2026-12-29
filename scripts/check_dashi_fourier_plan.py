from random import Random
from dashi_fourier_scalar import Phase, root_shift, chirp_exponents, centered_crt
from dashi_fourier_plan import Compiler, Plan, Cost, integer_convolution, multiply_digits
from dashi_extension_fourier_reference import direct

def run():
    rng=Random(369)
    count=0
    for p,d in ((2,1),(2,5),(3,1),(3,4),(5,3),(7,2)):
        n=p**d; size=n-n//p
        x=[rng.randrange(-4,5) for _ in range(size)]
        for e in (-n-1,-1,0,1,n//p,n+3):
            y=root_shift(x,p,d,e)
            assert root_shift(y,p,d,-e)==x
            assert root_shift(y,p,d,2)==root_shift(x,p,d,e+2)
            count+=2
        if p==3 and d==1:
            a,b=x
            assert root_shift(x,p,d,1)==[-b,a-b]
            count+=1
    assert Phase(9,3)==Phase(3,1)
    assert Phase(9,1)*Phase(3,1)==Phase(9,4)
    assert Phase(9,1)*Phase(9,-1)==Phase(1,0)
    count+=3
    for n in (6,9,27,54,250):
        assert list(chirp_exponents(n,10**9,257))==[k*k%n for k in range(10**9,10**9+257)]
        count+=1
    for q,g,lengths in ((97,5,(1,2,3,4,6,8,12,16,24,32,48)),
                       (109,6,(3,4,9,12,18,27,36,54)),
                       (337,10,(7,14,21,28,48)),(521,3,(5,8,13,26,40))):
        c=Compiler(q,g)
        for n in lengths:
            p=c.compile(n)
            x=[rng.randrange(q) for _ in range(n)]
            ref=direct(x,c.root(n),q)
            assert c.execute(p,x)==ref
            assert c.inverse(p,ref)==x
            count+=2
            for m in range(2,n):
                if n%m:
                    continue
                a,b=c.compile(m),c.compile(n//m)
                assert c.execute(Plan(n,"ct",Cost(),(a,b)),x)==ref
                count+=1
                from math import gcd
                if gcd(m,n//m)==1:
                    assert c.execute(Plan(n,"crt",Cost(),(a,b)),x)==ref
                    count+=1
    # Force both prime algorithms; automatic cost choice is not correctness evidence.
    c=Compiler(337,10); n=7; x=list(range(n)); ref=direct(x,c.root(n),c.q)
    assert c.execute(Plan(n,"rader",Cost(),(c.compile(6,False),)),x)==ref
    assert c.execute(Plan(n,"bluestein",Cost(),(c.compile(16,False),),16),x)==ref
    count+=2
    for a,b in (([-10,3,2],[6,-2,7]),([99]*4,[99]*5)):
        want=[sum(x*y for i,x in enumerate(a) for j,y in enumerate(b) if i+j==k) for k in range(len(a)+len(b)-1)]
        assert integer_convolution(a,b,8,[(97,5),(337,10)] if max(map(abs,a))<11 else [(97,5),(337,10),(521,3)])==want
        count+=1
    assert multiply_digits([9,9,9],[9,9],10,4,[(97,5),(109,6)])==[1,0,9,8,9]
    count+=1
    for f in (lambda:centered_crt([1],[5],3),lambda:integer_convolution([99],[99],1,[(97,5)])):
        try: f()
        except ValueError: count+=1
        else: raise AssertionError("invalid reconstruction accepted")
    print("PASS",count,"scalar, plan, exact signed convolution tests")
if __name__=="__main__":
    run()
