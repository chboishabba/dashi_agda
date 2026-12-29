#!/usr/bin/env python3
"""Joint affine hull exactness and original guarded nonlinear recovery."""
from random import Random
from check_pnp_affine_normal_components import canon,satisfies,Budget
from check_pnp_guarded_binary_boundary import binary_relation,guarded_boundary_point
from check_pnp_guarded_relation_consumer import affine_rechart,rechart_lift,consumer_point,hull_rows

def holds(C,R,x):
    return all(any((x>>i&1)==b for i,b in c) for c in C) and all(sum(((x>>i)&1)<<j for j,i in enumerate(P)) in S for P,S,E in R)

def eq(a,b,flip=0):return [((a,t),(b,t^1^flip)) for t in (0,1)]

def fixture(k):
    n=6*k;C=[];R=[];B=Budget(10**9)
    for j in range(k):
        a=6*j;P=tuple(range(a,a+3));Q=tuple(range(a+3,a+6))
        R.extend([(P,{1,2,4},binary_relation(3,{1,2,4},B)),(Q,{0,3,5,6},binary_relation(3,{0,3,5,6},B))])
        C+=eq(a,a+3)+eq(a+4,a+5)+eq(a+1,6*((j+1)%k)+2,1)
    return n,C,R

def main():
    rng=Random(3501);checked=accepted=points=0
    for n in range(1,9):
        for _ in range(70):
            R=[];C=[];B=Budget(10**8)
            for j in range(rng.randrange(1,7)):
                P=tuple(sorted(rng.sample(range(n),rng.randrange(1,min(4,n)+1))))
                S={x for x in range(1<<len(P)) if rng.randrange(2)}
                R.append((P,S,binary_relation(len(P),S,B)))
            for j in range(rng.randrange(n)):
                i=rng.randrange(n);a=rng.randrange(n);b=rng.randrange(2)
                C.extend(eq(i,a,b))
            t=affine_rechart(n,C,R,B)
            if t is not None:
                d,u,V,H=t;assert d<n
                actual={x for x in range(1<<n) if holds(C,R,x)}
                liftset={rechart_lift(u,V,y,B) for y in range(1<<d) if holds([],H,y)}
                assert actual==liftset
                points+=1<<d;accepted+=1
            checked+=1
    assert (checked,accepted,points)==(560,189,3185)
    for k in (3,6,12,24,48):
        n,C,R=fixture(k);B=Budget(200000);t=affine_rechart(n,C,R,B);assert t is not None
        d,u,V,H=t;assert d==k+1 and not H
        A=Budget(200000);B=Budget(200000)
        assert consumer_point(n,C,R,A,False) is None
        y=consumer_point(n,C,R,B,True);assert y is not None and holds(C,R,y)
        F=[]
        for P,S,E in R:
            F.extend(canon((1<<i,(w>>j)&1) for j,i in enumerate(P)) for w in range(1<<len(P)) if w not in S)
        F.extend(canon((1<<i,1^b) for i,b in c) for c in C)
        D=Budget(200000);x=guarded_boundary_point(n,F,D)
        assert x is not None and satisfies(x,(),F) and D.stats['guard_hull_exit']
        print('fixture',k,n,d,len(F),200000-A.left,200000-B.left,200000-D.left,flush=True)
    rng=Random(3502);old=new=checks=0
    for n in range(1,9):
        for _ in range(100):
            B=Budget(10**7);R=[]
            for j in range(rng.randrange(1,8)):
                P=tuple(sorted(rng.sample(range(n),rng.randrange(1,min(4,n)+1))))
                S={x for x in range(1<<len(P)) if rng.randrange(2)}
                R.append((P,S,binary_relation(len(P),S,B)))
            x=consumer_point(n,[],R,B,False);y=consumer_point(n,[],R,B,True)
            assert x is None or y is not None
            if y is not None:assert holds([],R,y);new+=1
            if x is not None:assert holds([],R,x);old+=1
            checks+=1
    assert (checks,old,new)==(800,280,353)
    print('PASS',checked,accepted,points,checks,old,new,flush=True)
if __name__=='__main__':main()
