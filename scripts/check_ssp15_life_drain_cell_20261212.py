"""Factored constant-divisor drain-count cell in actual B3/S23.
Classical binary long division; JMD Life direction; DASHI uniform drain.
Host routes decoded bits between stages; not autonomous Life feedback.
"""
from dataclasses import dataclass
from itertools import product
from check_ssp15_life_compiler_20261212 import G,lane,shift
from ssp15_life_pattern_20261212 import run

@dataclass(frozen=True)
class Cell:
    divisor:int
    width:int
    rails:tuple
    ticks:int
    pitch:int
    @classmethod
    def compile(cls,k):
        if not 1<=k<=16:raise ValueError('small fixed threshold only')
        w=max(1,(k-1).bit_length())
        rails=tuple((tuple(enumerate(tuple((r>>i)&1 for i in range(w))+(b,))),divmod(2*r+b,k))
                    for r in range(k) for b in (0,1))
        ticks=4*(12*(w+1)+20)
        return cls(k,w,rails,ticks,2*ticks+100)
    def eval(self,r,b,cap):
        if not 0<=r<1<<self.width or b not in (0,1) or cap<0:raise ValueError('cell input')
        bits=tuple((r>>i)&1 for i in range(self.width))+(b,)
        initial=set()
        for j,(t,_) in enumerate(self.rails):initial.update(shift(lane(t,bits),0,j*self.pitch))
        end,_,gas,ok=run(initial,self.ticks,cap)
        if not ok:return None,gas,False
        target=shift(G,self.ticks//4,self.ticks//4)
        hits=[label for j,(_,label) in enumerate(self.rails) if shift(target,0,j*self.pitch)<=end]
        assert len(hits)<=1
        return hits[0] if hits else None,gas,True
    def divide(self,n,bits,cap):
        if bits<1 or not 0<=n<1<<bits or cap<0:raise ValueError('counter extent')
        q=r=gas=0
        for i in range(bits-1,-1,-1):
            label,g,ok=self.eval(r,(n>>i)&1,cap-gas);gas+=g
            if not ok:return None,gas,False
            assert label is not None
            bit,r=label;q=(q<<1)|bit
        return (q,r),gas,True

def main():
    local=invalid=physical_stages=gas_total=0
    for k in (1,2,3,5,7):
        c=Cell.compile(k)
        for r,b in product(range(1<<c.width),(0,1)):
            label,gas,ok=c.eval(r,b,100_000_000);assert ok
            assert label==(divmod(2*r+b,k) if r<k else None)
            local+=1;invalid+=r>=k;gas_total+=gas
    c=Cell.compile(3)
    for n in (0,1,2,3,7,42,127,255):
        label,gas,ok=c.divide(n,8,100_000_000);assert ok and label==divmod(n,3)
        physical_stages+=8;gas_total+=gas
        if n==255:
            refused,used,ok=c.divide(n,8,gas-1);assert refused is None and not ok and used<=gas-1
            print(dict(divisor=3,seed=n,quotient=label[0],remainder=label[1],source_clock=2*label[0]+2,gas=gas,one_short_used=used))
    print(dict(local_boards=local,invalid_inputs=invalid,staged_boards=physical_stages,gas_total=gas_total,rails_for_3=len(c.rails),ticks_for_3=c.ticks))
if __name__=='__main__':main()
