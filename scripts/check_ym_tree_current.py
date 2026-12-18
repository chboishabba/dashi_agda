"""TG98. Finite algebra and counting regressions, no Wilson sampling."""

from math import comb
from random import Random
import sympy as sp
from check_ym_signed_replica_currents import F, I, prod, mul, inv, coeff, chi

def add(*xs):
    return tuple(map(sum,zip(*xs)))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def unit(rng):
    x=[F(rng.randrange(-6,7),30) for _ in range(3)]
    r=dot(x,x)
    return ((1-r)/(1+r),*(2*a/(1+r) for a in x))

def cubic(xs):
    ds=[add(x,(-1,0,0,0)) for x in xs]
    l=add(*ds)
    q=add(*(mul(ds[i],ds[j]) for j in range(4) for i in range(j)))
    b=sum(dot(x,x) for x in ds)
    return dot(l,l)/2+dot(l,q), b

def main():
    rng=Random(9801)
    n=0
    for _ in range(48):
        a,b=([unit(rng) for _ in range(4)] for _ in range(2))
        y=[]
        for mask in range(16):
            xs=[(b if mask>>i&1 else a)[i] for i in range(4)]
            t,d=cubic(xs)
            assert abs(1-prod(xs)[0]-t)<=1000*d*d
            y.append(t)
            n+=1
        for s in range(1,16):
            z=sum(chi(s,i)*(y[i]+y[15-i]) for i in range(16))/16
            if s.bit_count()!=2:
                assert z==0
                n+=1
    print(n,'noncommuting controls PASS',flush=True)
    for k in range(2,52):
        c,s=F(k*k-1,k*k+1),F(2*k,k*k+1)
        u=(c,s,F(0),F(0))
        h=coeff([u]*4,[inv(u)]*4)
        assert all(h[j]==-2*c*c*s*s for j in [3,5,6,9,10,12])
        assert h[15]==2*s**4 and h[3]*h[5]*h[6]<0
        n+=2
    # Count ordered displacement lists in the lifted lattice, including repeats.
    for m in range(1,7):
        for k in range(1,m+1):
            d=4*(k-1)
            count=sum(comb(d,j)*2**j*comb(2*m,j) for j in range(min(d,2*m)+1))
            assert count<=2**d*comb(2*m+d,d)<=(12*m)**(4*k)//k**(4*k)
            n+=1
    for m in [1,2,8,64]:
        for r in [2,3,4]:
            assert sum(sp.log(sp.E*m/j)**r for j in range(1,m+1)).evalf() <= m*3*sp.factorial(r)
            n+=1
    a,b,c=sp.symbols('a b c')
    assert sp.expand((a+b+c)**2-a*a-2*a*b-(b*b+2*(a+b)*c+c*c))==0
    # Exponentiated fields, pair and quartic weights are rational.
    for _ in range(50):
        f=[F(rng.randrange(1,9),5) for _ in range(4)]
        p,w=F(2,3),F(7,6)
        from math import prod as times
        z=times(f)
        both=lambda x:x+1/x
        b=[both((f[0]*x)**2/z) for x in f[1:]]
        sectors=[sum(b)*w/p**2,sum(both(z/x**2) for x in f)/w,both(z)*w*p**6]
        exact=[F(0)]*3
        signed=F(0)
        for mask in range(16):
            spins=[chi(1<<i,mask) for i in range(4)]
            k=abs(sum(spins))//2
            val=times(x**s for x,s in zip(f,spins))*p**(2*k*k-2)*w**times(spins)
            exact[k]+=val
            if k==0:
                signed+=val*spins[0]*spins[1]
        assert exact==sectors and signed==(b[0]-b[1]-b[2])*w/p**2
        n+=1
    # Seven-bit enumeration with arbitrary reversal-invariant face weights.
    for trial in range(40):
        a,b=[[rng.randint(1,30) for _ in range(8)] for _ in range(2)]
        f,g=(1,1) if trial%2==0 else (2,3)
        rows=[]
        for z in range(2):
            row=[0]*4
            for i in range(8):
                for j in range(8):
                    w=(z+1)*a[i^(7*z)]*b[j^(7*z)]*f**(i%2)*g**(j%2)
                    x,y=chi(3,i),chi(3,j)
                    row=[u+w*v for u,v in zip(row,[1,x,y,x*y])]
            rows.append(row)
        h,k=rows
        t,x,y,xy=[sum(col) for col in zip(*rows)]
        assert (t*xy-x*y)*h[0]*k[0]==(h[1]*k[0]-k[1]*h[0])*(h[2]*k[0]-k[2]*h[0])
        if trial%2==0:
            assert t*xy==x*y
        n+=1
    print(n+1,'total checks PASS')
if __name__=='__main__':
    main()
