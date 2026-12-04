from itertools import product
from collections import Counter

def B(z):
    a,b=z; return a+b, -a+2*b

def A(z):
    a,b=z; return -b,a-b

def split(z):
    a,b=z; d=(a+b+1)%3-1
    x,y=2*(a-d)-b,a-d+b
    assert x%3==y%3==0
    return d,(x//3,y//3)

def encode(z,n):
    out=[]
    for _ in range(n):
        d,z=split(z); out.append(d)
    return tuple(out),z

def decode(ds):
    z=(0,0)
    for d in reversed(ds):
        a,b=B(z); z=(a+d,b)
    return z

def digits(z,n): return encode(z,n)[0]

def add(z,w): return tuple(a+b for a,b in zip(z,w))

def neg(z): return tuple(-a for a in z)

def norm(z):
    a,b=z; return a*a-a*b+b*b

def run():
    total=0; fixed=[]; pairs=0
    for n in range(1,10):
        fs=0
        for ds in product((-1,0,1),repeat=n):
            z=decode(ds); assert digits(z,n)==ds
            assert digits(neg(z),n)==tuple(-d for d in ds)
            rd=digits(A(z),n); assert rd[0]==ds[0]
            assert digits(A(A(A(z))),n)==ds
            assert norm(A(z))==norm(z) and norm(B(z))==3*norm(z)
            assert rd[:n-1]==digits(A(decode(ds[:n-1])),n-1)
            if n>=2: assert rd[1]==(ds[1]-ds[0]+1)%3-1
            fs+=rd==ds; total+=1
        assert fs==3; fixed.append(fs)
        if n<=4:
            ss=list(product((-1,0,1),repeat=n))
            for x,y in product(ss,repeat=2):
                z,w=decode(x),decode(y); s=digits(add(z,w),n)
                assert digits(A(decode(s)),n)==digits(add(A(z),A(w)),n)
                assert s[:-1]==digits(add(decode(x[:-1]),decode(y[:-1])),n-1)
                pairs+=1
    print(f'PASS {total} signed addresses, {pairs} ordered addition/restriction pairs; fixed counts {fixed}')
    # Equal binary masks, distinct action consumers; even the output support differs.
    x=(1,1); y=(1,-1)
    assert tuple(map(abs,x))==tuple(map(abs,y))
    rx=digits(A(decode(x)),2); ry=digits(A(decode(y)),2)
    assert rx==(1,0) and ry==(1,1)
    print('PASS sign-loss obstruction:',x,y,'->',rx,ry)
if __name__=='__main__': run()
