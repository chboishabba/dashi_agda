"""Finite first-return criterion; uses the previous exact matrix receiver."""
from check_portfolio_return_leakage_20261208 import *


def memory_check(t,r):
    n=len(t); h=n-r
    a=block(t,0,r,0,r); b=block(t,r,n,0,r)
    c=block(t,0,r,r,n); d=block(t,r,n,r,n)
    dp=eye(h); memory=[]
    for j in range(h):
        memory.append(mul(c,mul(dp,b))); dp=mul(d,dp)
    first=next((j for j,v in enumerate(memory) if frob2(v)),None)
    full=eye(n); ap=eye(r); diffs=[]; xs=[eye(r)]
    for k in range(1,n+5):
        full=mul(t,full); ap=mul(a,ap)
        x=block(full,0,r,0,r); diff=sub(x,ap)
        if first is None or k<first+2: assert frob2(diff)==0
        if first is not None and k==first+2: assert diff==memory[first]
        # independently extend exact kernel, and test the direct convolution.
        estimate=mul(a,xs[-1]); dp=eye(h)
        for j in range(k-1):
            estimate=add(estimate,mul(c,mul(dp,mul(b,xs[k-2-j]))))
            dp=mul(d,dp)
        assert estimate==x
        diffs.append(diff); xs.append(x)
    assert (first is None)==all(frob2(v)==0 for v in diffs)
    return first, len(diffs)


def campaign_memory():
    count={'operators':0,'zero_memory':0,'nonzero_memory':0,'convolution_horizons':0,'delayed_returns':0,'both_nonzero_no_return':0}
    def check(t,r):
        first,steps=memory_check(t,r)
        count['operators']+=1; count['convolution_horizons']+=steps
        count['zero_memory' if first is None else 'nonzero_memory']+=1
        return first
    for vals in product(range(-2,3),repeat=4):
        check(mat(2,2,lambda i,j:F(vals[2*i+j],4)),1)
    rng=Random(369)
    for ix in range(128):
        n=3 if ix<64 else 4; r=1+ix%2
        check(mat(n,n,lambda i,j:F(rng.randrange(-3,4),3*n)),r)
    for h in range(1,13):
        n=h+1; t=mat(n,n,lambda i,j:F(i==(j+1)%n))
        assert check(t,1)==h-1; count['delayed_returns']+=1
    # The source exits to e1; the consumer can receive from e2;
    # those residual channels never meet. Both B and C are nonzero.
    t=((F(0),F(0),F(1)),(F(1),F(0),F(0)),(F(0),F(0),F(0)))
    assert check(t,1) is None
    assert frob2(block(t,1,3,0,1)) and frob2(block(t,0,1,1,3))
    count['both_nonzero_no_return']+=1
    return count

if __name__=='__main__': print(json.dumps(campaign_memory(),sort_keys=True))
