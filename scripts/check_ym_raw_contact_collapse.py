"""Exact incidence and harmonic-overlap tests for the raw NC1--4 chart.
Q8 is used ONLY for exact group arithmetic, not as a continuum gauge model.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

G = [tuple(s * (i == k) for i in range(4)) for k in range(4) for s in (1, -1)]
I = G[0]
BITS = list(product((0, 1), repeat=3))

def mul(a, b):
    w,x,y,z = a; v,i,j,k = b
    return (w*v-x*i-y*j-z*k, w*i+x*v+y*k-z*j,
            w*j-x*k+y*v+z*i, w*k+x*j-y*i+z*v)

def inv(a): return (a[0], -a[1], -a[2], -a[3])

def loop(u): return mul(mul(mul(u[0],u[1]),inv(u[2])),inv(u[3]))

def gauge(u, h): return (mul(h,u[0]),u[1],u[2],mul(h,u[3]))

def swap(u, v, bits, i, j):
    return tuple((v if bits[d] else u)[k] for k,d in enumerate((i,j,i,j)))

def main():
    rng=Random(369); n=0
    def check(x):
        nonlocal n
        assert x; n+=1
    for b in BITS:
        if len(set(b)) == 1: continue
        i,j=next((i,j) for i in range(3) for j in range(i+1,3) if b[i]!=b[j])
        for _ in range(48):
            u=tuple(rng.choice(G) for _ in range(4)); v=tuple(rng.choice(G) for _ in range(4))
            outputs=[]
            for h in G:
                gu=gauge(u,h)
                check(loop(gu)==mul(mul(h,loop(u)),inv(h)))
                outputs.append(loop(swap(gu,v,b,i,j)))
            check(set(outputs)==set(G)); check(len(set(outputs))==8)
            # Two vertex-disjoint plaquettes: independent gauge variables.
            U=tuple(rng.choice(G) for _ in range(4)); V=tuple(rng.choice(G) for _ in range(4))
            outputs2=[(loop(swap(gauge(u,h),v,b,i,j)),loop(swap(gauge(U,k),V,b,i,j))) for h,k in product(G,repeat=2)]
            check(set(outputs2)==set(product(G,repeat=2)))
    for _ in range(512):
        w=[Q(rng.randint(1,100),rng.randint(1,100)) for _ in range(4)]
        H=4/sum(1/a for a in w) # 8 weights in 4 antipodal pairs
        f=[Q(rng.randint(-8,8),3) for _ in range(8)]; B=max(map(abs,f))
        rect=sum((-1)**sum(b)*x for b,x in zip(BITS,f))
        for i,j in product(range(4),repeat=2):
            if i==j: continue
            a,b=w[i],w[j]
            check(H*(a+b)<=8*a*b)
            check(H**2<=16*a*b)
            check((H*rect**2/32)**2 <= 64*B**4*a*b)
        # Derivative of the harmonic weight and the actual contact square.
        N=3
        wp=[a*rng.randint(-16*N,16*N) for a in w]
        Hp=H**2/4*sum(da/a**2 for a,da in zip(w,wp))
        fp=[4*N*B*Q(rng.randint(-10,10),10) for _ in f]
        rectp=sum((-1)**sum(b)*x for b,x in zip(BITS,fp))
        Cp=(Hp*rect**2+2*H*rect*rectp)/32
        check(abs(Hp)<=16*N*H)
        check(abs(Cp)<=48*N*B**2*H)
        # Projection onto any ONE odd character on the raw orbit.
        p=[a/sum(w) for a in w]; f=[Q(rng.randint(-8,8),3) for _ in w]; B=max(map(abs,f))/2
        for chi in product((-1,1),repeat=4):
            z=[a*b for a,b in zip(f,chi)]; m=sum(a*b for a,b in zip(p,z))
            var=sum(a*(b-m)**2 for a,b in zip(p,z))
            check(var==sum(p[i]*p[j]*(z[i]-z[j])**2 for i,j in product(range(4),repeat=2))/2)
            check(var<=8*B**2*sum(p[i]*p[j] for i,j in product(range(4),repeat=2) if i!=j))
    # Chernoff constant: e > 1+1+1/2+1/6=8/3.
    check(sum(Q(1,x) for x in (1,1,2,6))==Q(8,3))
    check((1-Q(3,8))/2-Q(1,4)==Q(1,16))
    print('PASS',n,'exact controls: mixed gauge plaquettes, independent pairs, harmonic/contact and singleton screening')

if __name__=='__main__': main()
