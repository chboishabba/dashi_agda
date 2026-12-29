"""Section68: fixed-cap actual ED replay with a charged dominant-block snapshot."""
from bisect import bisect_left
from collections import Counter, defaultdict
from itertools import permutations, product
from math import factorial, prod
import json
from check_pnp_element_distinctness_20261130 import step, run, encode


def describe(words, w, trace, cap, b):
    assert len(trace) <= cap
    # Full fixed candidate edge range, independent of input; last partial group ignored.
    counts = Counter(min(h,j) for q,h,p,r,j,z,v in trace if h != j)
    cuts = tuple(min(range(i,i+b),key=lambda k:(counts[k],k))
                 for i in range(0,cap-b+1,b))
    owner = lambda h: bisect_left(cuts,h)
    bounds = (-1,)+cuts+(cap+1,)
    crossing = {t+1 for t,(q,h,p,r,j,z,v) in enumerate(trace) if owner(h)!=owner(j)}
    assert len(crossing)*b <= len(trace)
    reads = {p:(t,owner(h)) for t,(q,h,p,r,j,z,v) in enumerate(trace) if z>p}
    wordpos = [tuple(range(i*(w+1)+1,(i+1)*(w+1))) for i in range(len(words))]
    assert len(reads)==len(encode(words,w))
    whole = defaultdict(list); exceptional = {}
    for i,P in enumerate(wordpos):
        O={reads[p][1] for p in P}
        if len(O)==1: whole[next(iter(O))].append(i)
        else: exceptional[i]=words[i]
    assert len(exceptional)<=len(crossing)
    h=sum(map(len,whole.values())); split=None; snap=(); dominant=None
    if h>=2 and max(map(len,whole.values()))*4>3*h:
        dominant=max(whole,key=lambda j:len(whole[j])); I=whole[dominant]
        split=reads[wordpos[I[len(I)//2]][0]][0]
        lo,hi=bounds[dominant]+1,bounds[dominant+1]
        tape={0:'L'}
        for q,j,p,r,k,z,v in trace[:split]: tape[j]=v
        snap=tuple(tape.get(j,'_') for j in range(lo,hi+1))
    marks=sorted({0,len(trace)}|crossing|({split} if split is not None else set()))
    def mark(t):
        if t==0: return ('copy',1,0)
        q,j,p,r,k,z,v=trace[t-1]; return r,k,z
    pieces=defaultdict(list)
    def key(j,t): return (j,int(j==dominant and t>=split)) if split is not None else (j,0)
    for a,z in zip(marks,marks[1:]):
        u,v=mark(a),mark(z); j=owner(u[1]); pieces[key(j,a)].append((a,z,u,v))
    assigned=defaultdict(list)
    for j,I in whole.items():
        for i in I: assigned[key(j,reads[wordpos[i][0]][0])].append(i)
    # Every whole word belongs to exactly one space-time piece.
    assert all(len({key(reads[p][1],reads[p][0]) for p in wordpos[i]})==1
               for I in assigned.values() for i in I)
    left=set()
    if h>=2:
        for K,I in assigned.items():
            if h<=4*len(I)<=3*h: left={K}; break
        if not left:
            count=0
            for K,I in assigned.items():
                left.add(K); count+=len(I)
                if count*4>=h: break
        k=sum(len(assigned[K]) for K in left)
        assert h<=4*k<=3*h
    return dict(cuts=cuts,bounds=bounds,pieces=dict(pieces),exceptional=exceptional,
                assigned=dict(assigned),left=left,dominant=dominant,split=split,snapshot=snap,
                total=len(trace),h=h,crossings=len(crossing))


def replay_piece(inp,L,K):
    j,late=K; lo,hi=L['bounds'][j]+1,L['bounds'][j+1]
    tape=({i:v for i,v in zip(range(lo,hi+1),L['snapshot'])} if late
          else ({0:'L'} if lo==0 else {}))
    events=[]; reads=[]
    for a,z,u,v in L['pieces'][K]:
        q,h,p=u
        for t in range(a,z):
            if q in ('yes','no') or not lo<=h<=hi: return None
            x=inp[p] if q=='copy' and p<len(inp) else '_'
            if q=='copy' and p>=len(inp): return None
            r,w,d,read=step(q,tape.get(h,'_'),x); tape[h]=w
            if read: reads.append(p)
            events.append(t); q,h,p=r,h+d,p+read
        if (q,h,p)!=v: return None
    if j==L['dominant'] and not late:
        if tuple(tape.get(i,'_') for i in range(lo,hi+1))!=L['snapshot']: return None
    return events,reads


def verify(words,w,L):
    if any(words[i]!=v for i,v in L['exceptional'].items()): return False
    inp=encode(words,w); E=[]; R=[]
    for K in L['pieces']:
        out=replay_piece(inp,L,K)
        if out is None:return False
        e,r=out; E.extend(e);R.extend(r)
    assert sorted(E)==list(range(L['total'])) and sorted(R)==list(range(len(inp)))
    return True


def campaign():
    C=Counter(); rows=[]
    for m in (2,3,4):
        w=(m-1).bit_length(); universe=list(product(range(m),repeat=m))
        original={x:run(encode(x,w)) for x in universe}; cap=max(len(t) for _,t in original.values())+1
        for b in (2,4,cap):
            for x in permutations(range(m)):
                yes,t=original[x]; assert yes
                L=describe(x,w,t,cap,b); assert verify(x,w,L)
                C['labels']+=1; C['snapshots']+=L['split'] is not None
                C['snapshot_cells']+=len(L['snapshot']); C['crossings']+=L['crossings']
                hits=[]
                for y,(ans,_) in original.items():
                    ok=verify(y,w,L); C['candidate_replays']+=1
                    if ok: assert ans; hits.append(y); C['positive_replays']+=1
                I=sorted(i for K in L['left'] for i in L['assigned'][K]);
                J=sorted(i for K in L['assigned'] if K not in L['left'] for i in L['assigned'][K])
                if I and J:
                    P={tuple(y[i] for i in I) for y in hits}; Q={tuple(y[i] for i in J) for y in hits}
                    assert len(hits)==len(P)*len(Q)
                    assert len(hits)<=factorial(len(I))*factorial(len(J))
                    C['balanced_capacity']+=1
                    for a,c in product(P,Q):
                        y=list(x)
                        for i,v in zip(I,a):y[i]=v
                        for i,v in zip(J,c):y[i]=v
                        assert verify(y,w,L);C['splices']+=1
                if L['snapshot']:
                    bad=dict(L,snapshot=tuple('!' for _ in L['snapshot']))
                    assert not verify(x,w,bad); C['tampered_snapshots']+=1
            rows.append(dict(m=m,b=b,cap=cap))
    # A randomized countercontrol: full-universe ED is permutation testing.
    for m in (2,3,4,5):
        prime=17
        for x in product(range(m),repeat=m):
            roots=sum(prod((r-v)%prime for v in x)%prime==
                      prod((r-v)%prime for v in range(m))%prime
                      for r in range(prime))
            if len(set(x))==m: assert roots==prime
            else: assert roots<=m-1
            C['fingerprint_inputs']+=1; C['fingerprint_evaluations']+=prime
    # Exact rational-free AM-GM controls: (a+b)^2 >= 4ab.
    for T,b in product(range(1,257),range(1,65)):
        ell=T.bit_length(); assert (T*ell+b*b)**2>=4*T*ell*b*b; C['amgm']+=1
    return dict(status='PASS',stats=dict(C),rows=rows,
                scope='ED fixed-cap forward labels and backward piece replay, including forced dominant split; no randomized or MCSP lower bound')

if __name__=='__main__': print(json.dumps(campaign(),indent=2))
