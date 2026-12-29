#!/usr/bin/env python3
"""Independent arbitrary-precision oracle for the u32 CRT grouping shader.
No Vulkan or proof-kernel claim. Reuse the production primes and word bounds.
"""
import random
P0, P1 = 998244353, 1004535809
MASK = (1 << 32) - 1
INV = pow(P0, -1, P1)
NEG = -pow(P1, -1, 1 << 32) & MASK
ENCODED = (INV << 32) % P1

def require(ok):
    if not ok:
        raise ValueError("arithmetic/refusal mismatch")

def add(a,b):
    return (a+b)&MASK, (a+b)>>32

def crt(a,b,bound,padded=False):
    require(0<=a<P0 and 0<=b<P1)
    if padded:
        require(a==b==0)
        return 0
    d=b-a if b>=a else b+P1-a
    ab=d*ENCODED; q=((ab&MASK)*NEG)&MASK; mp=q*P1
    zero,c=add(ab&MASK,mp&MASK); require(zero==0)
    v=(ab>>32)+(mp>>32)+c; v=v-P1 if v>=P1 else v
    x=P0*v; l,c=add(x&MASK,a); h=(x>>32)+c
    z=(h<<32)|l; require(z<=bound)
    return z

def group(a,b):
    lo,c0=add(a&MASK,((b&MASK)<<16)&MASK)
    hi,c1=add(a>>32,((b&MASK)>>16)|(((b>>32)<<16)&MASK))
    hi,c2=add(hi,c0)
    return lo+(hi<<32)+(((b>>32)>>16)+c1+c2)*(1<<64)

def integer(words):
    return sum(v<<(32*i) for i,v in enumerate(words))

def main():
    rng=random.Random(369)
    pairs=products=refusals=0
    for bound in (2*65535**2,2*4096*65535**2,2*524288*65535**2,P0*P1-1):
        for _ in range(25000):
            a,b=(rng.randrange(bound+1) for _ in range(2))
            x=crt(a%P0,a%P1,bound); y=crt(b%P0,b%P1,bound)
            require(x==a and y==b and group(x,y)==a+(b<<16)); pairs+=1
    for n in (1,2,3,7,31,64,255,256,257,1024):
        for mode in range(4):
            m=n//2+1
            def words(k):
                return [0 if mode==0 else MASK if mode==1 else rng.getrandbits(32) for _ in range(k)]
            a,b=words(n),words(m)
            aa=[v for x in a for v in (x&65535,x>>16)]
            bb=[v for x in b for v in (x&65535,x>>16)]
            cc=[0]*(len(aa)+len(bb)-1)
            for i,x in enumerate(aa):
                for j,y in enumerate(bb): cc[i+j]+=x*y
            cc.append(0)
            bound=2*min(n,m)*65535**2
            coeff=[crt(c%P0,c%P1,bound) for c in cc]
            groups=[group(coeff[i],coeff[i+1]) for i in range(0,len(coeff),2)]
            carry=0; out=[]
            for i in range(len(groups)+2):
                z=sum((groups[i-j]>>(32*j))&MASK for j in range(3) if 0<=i-j<len(groups))
                trans=tuple((z+k)>>32 for k in range(3))
                require(all(0<=v<=2 for v in trans))
                out.append((z+carry)&MASK); carry=trans[carry]
            require(carry==0 and out[-2:]==[0,0] and integer(out)==integer(a)*integer(b))
            products+=1
    for args in ((P0,0,99,False),(0,P1,99,False),(1,0,99,True),(0,1,99,True),(100,100,99,False)):
        try: crt(*args)
        except ValueError: refusals+=1
        else: raise ValueError("admitted invalid residue")
    print(f"CRT_GROUP_WORD_MODEL_PASS pairs={pairs} full_products={products} refusals={refusals}",flush=True)

if __name__=="__main__":
    main()
