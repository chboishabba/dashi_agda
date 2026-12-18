from itertools import product
from collections import Counter

def B(z):
    a,b=z; return a+b,-a+2*b

def A(z):
    a,b=z; return -b,a-b

def split(z):
    a,b=z; d=(a+b+1)%3-1
    x,y=2*(a-d)-b,a-d+b
    assert x%3==y%3==0
    return d,(x//3,y//3)

def digits(z,n):
    out=[]
    for _ in range(n):
        d,z=split(z);out.append(d)
    return tuple(out)

def decode(ds):
    z=(0,0)
    for d in reversed(ds):
        a,b=B(z);z=(a+d,b)
    return z

def neg(ds): return tuple(-d for d in ds)
def mask(ds): return tuple(map(abs,ds))
def rot(ds): return digits(A(decode(ds)),len(ds))
def hist(ds):
    r=rot(ds);return mask(ds),mask(r),mask(rot(r))

def advance(c,d):
    p,q=c
    a,cp=split((p[0],p[1]+d))
    b,cq=split((q[0]-d,q[1]-d))
    return (abs(d),abs(a),abs(b)),(cp,cq)

def automaton():
    states=[((0,0),(0,0))]; edges={}
    for c in states:
        edges[c]=[]
        for d in (-1,0,1):
            o,t=advance(c,d); edges[c].append((o,t))
            if t not in states:states.append(t)
    return states,edges

def determinize(edges):
    start=frozenset([((0,0),(0,0))]); states=[start]; out={}
    for s in states:
        nxt={}
        for c in s:
            for o,t in edges[c]:nxt.setdefault(o,set()).add(t)
        out[s]={o:frozenset(t) for o,t in nxt.items()}
        # Deterministic ordering depends on initial traversal. Sort labels
        # in the caller only if also recalculating the equitable partition.
        for t in out[s].values():
            if t not in states:states.append(t)
    return states,out

def count(nmax):
    s,e=automaton(); ds,de=determinize(e)
    assert len(s)==21 and len(ds)==11
    freq={ds[0]:1}; counts=[]
    for n in range(1,nmax+1):
        nxt=Counter()
        for k,v in freq.items():
            for t in de[k].values():nxt[t]+=v
        freq=nxt; counts.append(sum(freq.values()))
    return counts

def run():
    total=probes=0
    s,e=automaton(); ds,de=determinize(e)
    # Count-only equitable partition computed by iterative row signatures.
    blocks=[set(ds)]
    while True:
        refined=[]
        for block in blocks:
            groups={}
            for state in block:
                sig=tuple(sum(t in b for t in de[state].values()) for b in blocks)
                groups.setdefault(sig,set()).add(state)
            refined.extend(groups.values())
        if len(refined)==len(blocks):break
        blocks=refined
    assert len(blocks)==5
    counts=count(30)
    assert counts[:9]==[2,5,14,41,119,341,971,2756,7808]
    assert counts[-1]==23687332342649
    for n in range(1,10):
        powers=[(1,0)]; buckets=Counter()
        for _ in range(n-1):powers.append(B(powers[-1]))
        for d in product((-1,0,1),repeat=n):
            c=s[0]; obs=[]
            for v in d:
                o,c=advance(c,v);obs.append(o)
            h=hist(d)
            assert tuple(zip(*obs))==h and hist(neg(d))==h
            assert rot(rot(rot(d)))==d
            buckets[h]+=1
            z=decode(d)
            for i,p in enumerate(powers):
                shifted=digits((z[0]+p[0],z[1]+p[1]),n)
                assert shifted[:i]==d[:i]
                assert shifted[i]==(d[i]+2)%3-1
                recovered=0 if d[i]==0 else (-1 if shifted[i]==0 else 1)
                assert recovered==d[i];probes+=1
            total+=1
        assert len(buckets)==counts[n-1]
        print(n,len(buckets),dict(sorted(Counter(buckets.values()).items())))
    assert total==29523 and probes==250959
    assert hist((-1,-1,0,0,-1))==hist((-1,-1,0,0,1))
    print('PASS',total,'streamed histories,',probes,'translation probes; 21/11/5 states')
    print('counts',counts)

if __name__=='__main__':run()
