#!/usr/bin/env python3
"""Per-stage DIT block/stride and exact Montgomery-word reference.
The production C++/SPIR-V paths remain independently tested by their
native and hardware referees. This is a finite source-level model.
"""
from random import Random
R=1<<32
MASK=R-1

def reverse(x,b):
    y=0
    for _ in range(b):
        y=2*y+(x&1)
        x>>=1
    return y

def main():
    rng=Random(369)
    checks=words=stages=transforms=0
    for p in (998244353,1004535809):
        inv=1
        for _ in range(5):
            inv=inv*(2-p*inv)&MASK
        ni=(-inv)&MASK
        ri=pow(R%p,p-2,p)
        assert (p*ni+1)%R==0
        def mont(a,b):
            nonlocal words
            xy=a*b
            lo,hi=xy&MASK,xy>>32
            q=lo*ni&MASK
            qp=q*p
            carry=lo+(qp&MASK)
            t=hi+(qp>>32)+(carry>>32)
            assert carry&MASK==0 and t<2*p<R
            z=t-p if t>=p else t
            assert z==a*b*ri%p
            words+=1
            return z
        for b in range(1,9):
            for _ in range(3):
                for inverse in (False,True):
                    n=1<<b
                    a=[rng.randrange(p) for _ in range(n)]
                    v=[a[reverse(i,b)]*R%p for i in range(n)]
                    assert all(reverse(reverse(i,b),b)==i for i in range(n))
                    for s in range(1,b+1):
                        length=1<<s
                        h=length//2
                        w=pow(3,(p-1)//length,p)
                        if inverse: w=pow(w,p-2,p)
                        for i in range(n//2):
                            j=i%h;k=(i//h)*length+j
                            x=v[k];y=mont(v[k+h],pow(w,j,p)*R%p)
                            v[k],v[k+h]=(x+y)%p,(x-y)%p
                        stride=n//length
                        for block in range(stride):
                            off=reverse(block,b-s)
                            for k in range(length):
                                want=sum(a[off+stride*j]*pow(w,j*k,p) for j in range(length))%p
                                assert v[block*length+k]==want*R%p
                                checks+=1
                        stages+=1
                    transforms+=1
    print(f"NTT_STAGE_MODEL_PASS transforms={transforms} stages={stages} coordinates={checks} words={words}",flush=True)
if __name__=="__main__":
    main()
