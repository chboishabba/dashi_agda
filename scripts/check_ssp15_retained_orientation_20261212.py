"""Retained exact semantic-core/effect fibre of the original Agda weave.
Reuse prior signed prefix monoid. No inferred address or group action.
"""
from itertools import product
from random import Random
from check_ssp15_hyperfabric_prefix import identity, event, join, repeat, I, P

Z=(0,)*6
# Tags -1,0,+1 encode the actual three constructors, including oriented zero.
def canon(n):return ((n>0)-(n<0),abs(n))
def value(x):return x[0]*x[1]
def literal_lane(x,d):
    tag,n=x
    if d==1:
        if tag==0:return (1,1)
        if tag==1:return (1,n+1)
        if n==0:return (1,1)
        if n==1:return (0,0)
        return (-1,n-1)
    if tag==0:return (-1,1)
    if tag==-1:return (-1,n+1)
    if n==0:return (-1,1)
    if n==1:return (0,0)
    return (1,n-1)

def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def effect(op):
    # build, remove, introduce, inverse, invariant unit, refine
    return tuple((54 if op==0 else 1) if j==op else 0 for j in range(6))
def literal(w,state):
    lanes,units,e=state;lanes=list(lanes)
    for op,i in w:
        if op in (2,3):lanes[i]=literal_lane(lanes[i],1 if op==2 else -1)
        if op==4:units+=1
        e=plus(e,effect(op))
    return tuple(lanes),units,e

def compose(a,b):return join(a[0],b[0]),plus(a[1],b[1]),a[2]+b[2]
def compile_word(w):
    s=(identity(),Z,0)
    for op,i in w:
        p=event(i,1 if op==2 else -1,I) if op in (2,3) else identity()
        s=compose(s,(p,effect(op),1))
    return s

def power(s,n):return repeat(s[0],n),tuple(n*x for x in s[1]),n*s[2]
def touched(l,u):return l!=0 or u!=0
def apply(s,state):
    (lanes,units,e)=state;prefix,counts,_=s
    out=[];residual={}
    for i,(x,(d,l,u)) in enumerate(zip(lanes,prefix[0])):
        if touched(l,u):
            out.append(canon(value(x)+d))
            if value(x)==0 and x[0]!=0:residual[i]=x[0]
        else:out.append(x)
    return (tuple(out),units+counts[4],plus(e,counts)),residual

def reopen(s,end,residual):
    lanes,units,e=end;prefix,counts,_=s;out=[];allowed=set()
    for i,(x,(d,l,u)) in enumerate(zip(lanes,prefix[0])):
        if not touched(l,u):out.append(x);continue
        if x!=canon(value(x)):raise ValueError('noncanonical touched endpoint')
        n=value(x)-d
        if n==0:
            allowed.add(i);out.append((residual.get(i,0),0))
        else:out.append(canon(n))
    if any(i not in allowed or t not in (-1,1) for i,t in residual.items()):raise ValueError('residual outside exact fibre')
    if units<counts[4] or any(x<y for x,y in zip(e,counts)):raise ValueError('negative prior effect')
    return tuple(out),units-counts[4],tuple(x-y for x,y in zip(e,counts))

def main():
    rng=Random(369);checks=multis=prefixes=huge=0
    tags=[(-1,n) for n in range(4)]+[(0,0)]+[(1,n) for n in range(4)]
    for length in range(9):
        for ops in product((2,3),repeat=length):
            w=[(op,0) for op in ops];s=compile_word(w)
            for x in tags:
                st=((x,)+((0,0),)*14,2,(4,3,2,1,0,5));end,r=apply(s,st)
                assert end==literal(w,st) and reopen(s,end,r)==st;checks+=1
    for _ in range(512):
        w=[(rng.randrange(6),rng.randrange(15)) for _ in range(rng.randrange(1,40))]
        st=(tuple(rng.choice(tags) for _ in P),rng.randrange(5),tuple(rng.randrange(5) for _ in Z))
        s=compile_word(w);j=rng.randrange(len(w)+1)
        assert s==compose(compile_word(w[:j]),compile_word(w[j:]));n=rng.randrange(8)
        r=power(s,n);assert r==compile_word(w*n);end,f=apply(r,st)
        assert end==literal(w*n,st) and reopen(r,end,f)==st;multis+=1
        for k in (0,j,len(w)):
            q=compile_word(w[:k]);z,g=apply(q,st);assert z==literal(w[:k],st) and reopen(q,z,g)==st;prefixes+=1
        q=2**1024+7;R=power(s,q);assert R==compose(power(s,q-1),s)
        z,g=apply(R,st);assert reopen(R,z,g)==st;huge+=1
    # Exact zero fibre: two touched zero lanes collapse 9 distinct inputs;
    # a third untouched oriented zero survives in the endpoint itself.
    s=compile_word([(2,0),(3,0),(3,1),(2,1)]);ends=set();res=set()
    for a,b in product((-1,0,1),repeat=2):
        st=(((a,0),(b,0),(1,0))+((0,0),)*12,0,Z);z,r=apply(s,st)
        assert z[0][2]==(1,0) and reopen(s,z,r)==st;ends.add(z);res.add(tuple(sorted(r.items())))
    assert len(ends)==1 and len(res)==9
    try:reopen(s,z,{2:1})
    except ValueError:pass
    else:raise AssertionError('outside scope residual accepted')
    print(f'lane_cases={checks} multi_cases={multis} prefix_cases={prefixes} huge_cases={huge} zero_fibre={len(res)}')
if __name__=='__main__':main()
