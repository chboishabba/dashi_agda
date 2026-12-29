"""Exact finite reachable-observable Hankel rank controls."""
from check_portfolio_return_leakage_20261208 import *


def rank(a):
    rows=[list(row) for row in a]; k=0
    for j in range(len(rows[0])):
        p=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if p is None: continue
        rows[k],rows[p]=rows[p],rows[k]
        x=rows[k][j]; rows[k]=[v/x for v in rows[k]]
        for i in range(k+1,len(rows)):
            x=rows[i][j]
            if x: rows[i]=[a-x*b for a,b in zip(rows[i],rows[k])]
        k+=1
        if k==len(rows): break
    return k


def check(t,r):
    n=len(t); h=n-r
    b=block(t,r,n,0,r); c=block(t,0,r,r,n); d=block(t,r,n,r,n)
    reach=[b]; observe=[c]; memory=[mul(c,b)]
    for j in range(1,2*h-1):
        reach.append(mul(d,reach[-1])); observe.append(mul(observe[-1],d))
        memory.append(mul(c,reach[-1]))
    R=mat(h,h*r,lambda i,j:reach[j//r][i][j%r])
    O=mat(h*r,h,lambda i,j:observe[i//r][i%r][j])
    H=mat(h*r,h*r,lambda i,j:memory[i//r+j//r][i%r][j%r])
    assert H==mul(O,R)
    rr,oo,hh=rank(R),rank(O),rank(H)
    assert hh<=min(rr,oo)
    assert (hh==0)==all(not frob2(v) for v in memory[:h])
    # The kernel of observation restricted to the reachable carrier.
    # dim(R intersect ker O) = rank R - rank OR.
    assert 0<=rr-hh<=h-oo
    return hh,rr


def campaign_hankel():
    counts={'operators':0,'zero_rank':0,'strict_reduction':0,'delayed_full_rank':0,'invisible_reachable':0}
    def run(t,r):
        h=len(t)-r; k,rr=check(t,r)
        counts['operators']+=1; counts['zero_rank']+=int(k==0)
        counts['strict_reduction']+=int(k<h)
        counts['invisible_reachable']+=int(k<rr)
        return k
    for vals in product(range(-2,3),repeat=4):
        run(mat(2,2,lambda i,j:F(vals[2*i+j],4)),1)
    rng=Random(369)
    for ix in range(128):
        n=3 if ix<64 else 4; r=1+ix%2
        run(mat(n,n,lambda i,j:F(rng.randrange(-3,4),3*n)),r)
    for h in range(1,13):
        n=h+1; t=mat(n,n,lambda i,j:F(i==(j+1)%n))
        assert run(t,1)==h; counts['delayed_full_rank']+=1
    t=((F(0),F(0),F(1)),(F(1),F(0),F(0)),(F(0),F(0),F(0)))
    assert run(t,1)==0
    return counts

if __name__=='__main__': print(json.dumps(campaign_hankel(),sort_keys=True))
