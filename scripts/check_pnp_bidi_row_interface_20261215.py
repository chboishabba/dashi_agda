"""Exact bidirectional paid-row interface; original incidence, no planted labels.
Classical frontier DP; capped layers never certify refusal. Python reference.
"""
import collections,itertools,json,random,sys,time
from pathlib import Path
P=Path(__file__).resolve().parent

def bits(a):return sum(1<<i for i in set(a))
def ids(b):
    while b:
        l=b&-b;yield l.bit_length()-1;b^=l

def prepare(C,n,bank,pins):
    M=[bits(c) for c in C];assert all(len(c)==3 and len(set(c))==3 and all(0<=r<n for r in c) for c in C)
    B=set(bank);U=(1<<n)-1
    for j in pins:
        assert j in B and M[j]&U==M[j];U^=M[j]
    A=[j for j in sorted(B) if M[j]&U==M[j]]
    return M,U,A

def ordering(C,M,U,A,policy):
    if policy=='natural':return list(ids(U))
    assert policy in ('greedy','rank')
    # Minimize the new future-row interface; break ties by original live degree.
    post={r:[j for j in A if r in C[j]] for r in ids(U)};R=U;F=0;order=[];remaining=set(A);prefix={};rankAll=len(basis(M[j] for j in A))
    while R:
        if policy=='rank':
            # A dependency basis of the remaining columns. For a removed
            # group K, rank loss = |K|-rank(proj_K ker A_remaining).
            D={};sig={j:0 for j in remaining};nk=0
            for j in sorted(remaining):
                v=M[j];p=1<<j
                while v and v.bit_length()-1 in D:
                    w,q=D[v.bit_length()-1];v^=w;p^=q
                if v:D[v.bit_length()-1]=(v,p)
                else:
                    for h in ids(p):sig[h]|=1<<nk
                    nk+=1
            suffixRank=len(D)
        def score(r):
            f=F
            for j in post[r]:f|=M[j]
            f&=R&~(1<<r)
            if policy=='rank':
                K=[j for j in post[r] if j in remaining];B=prefix.copy()
                for j in K:
                    v=M[j]
                    while v and v.bit_length()-1 in B:v^=B[v.bit_length()-1]
                    if v:B[v.bit_length()-1]=v
                dim=len(B)+suffixRank-len(K)+len(basis(sig[j] for j in K))-rankAll
                assert 0<=dim<=f.bit_count()
                return (dim,f.bit_count(),len(post[r]),r)
            return (f.bit_count(),len(post[r]),r)
        r=min(ids(R),key=score);order.append(r)
        for j in post[r]:
            F|=M[j]
            if policy=='rank' and j in remaining:
                remaining.remove(j);v=M[j]
                while v and v.bit_length()-1 in prefix:v^=prefix[v.bit_length()-1]
                if v:prefix[v.bit_length()-1]=v
        R^=1<<r;F&=R
    return order

def chart(C,n,bank,pins,policy):
    M,U,A=prepare(C,n,bank,pins);order=ordering(C,M,U,A,policy);pos={r:i for i,r in enumerate(order)};K=[[] for r in order]
    for j in A:K[min(pos[r] for r in C[j])].append(j)
    F=[0];R=U
    for r,L in zip(order,K):
        f=F[-1]
        for j in L:f|=M[j]
        R^=1<<r;F.append(f&R)
    assert F[-1]==0
    return M,U,A,order,K,F

def basis(vectors):
    D={}
    for v in vectors:
        while v and v.bit_length()-1 in D:v^=D[v.bit_length()-1]
        if v:D[v.bit_length()-1]=v
    return D

def remainder(v,D):
    q=0
    while v:
        k=v.bit_length()-1
        if k in D:v^=D[k]
        else:q|=1<<k;v^=1<<k
    return q

def syndrome(D,n):
    # Linear readback, byte tables: exact GF(2) remainder of any original mask.
    unit=[remainder(1<<r,D) for r in range(n)];tables=[]
    for i in range(0,n,8):
        t=[0]*256
        for v in range(1,256):
            b=v&-v;k=i+b.bit_length()-1;t[v]=t[v^b]^(unit[k] if k<n else 0)
        tables.append(t)
    return tables

def read(v,tables):
    q=0;i=0
    while v:
        q^=tables[i][v&255];v>>=8;i+=1
    return q

def solve(C,n,bank,pins=(),policy='greedy',mode='bidi',state_cap=4096,work_cap=150000,seconds=3,affine=False):
    start=time.monotonic();M,U,A,order,K,F=chart(C,n,bank,pins,policy);N=len(order)
    lo=0;hi=N;L={0:None};R={0:None};left=[];right=[];records=[];work=0;generated=0;duplicates=0;peak=1;blocked=set();status='UNKNOWN';W=None;reason='cap'
    assert mode in ('forward','bidi') and state_cap>=1 and work_cap>=0
    past=[0]
    for r in order:past.append(past[-1]|1<<r)
    cache={};affineTests=affineRejected=basisColumns=0
    def admitted(q,t,side):
        nonlocal affineTests,affineRejected,basisColumns
        if not affine:return True
        key=(side,t)
        if key not in cache:
            v=[M[j] for L in (K[t:] if side=='L' else K[:t]) for j in L];basisColumns+=len(v);cache[key]=syndrome(basis(v),n)
        target=(U^past[t])^q if side=='L' else past[t]|q
        affineTests+=1;ok=not read(target,cache[key]);affineRejected+=not ok
        return ok
    while True:
        if not L or not R:status='REFUSED';reason='empty complete layer';break
        if lo==hi:
            meet=L.keys()&R.keys()
            if not meet:status='REFUSED';reason='disjoint complete layers';break
            m=min(meet);W=list(pins);x=m
            for layer in reversed(left):
                x,j=layer[x]
                if j is not None:W.append(j)
            assert x==0;x=m
            for layer in reversed(right):
                x,j=layer[x]
                if j is not None:W.append(j)
            assert x==0;W=sorted(W);assert sorted(r for j in W for r in C[j])==list(range(n));status='WITNESS';reason='interface meet';break
        if work>=work_cap or time.monotonic()-start>=seconds:break
        sides=['L'] if mode=='forward' else ['L','R'];sides=[s for s in sides if s not in blocked]
        if not sides:break
        side=min(sides,key=lambda s:(len(L) if s=='L' else len(R),F[lo+1 if s=='L' else hi-1].bit_count(),s));i=lo if side=='L' else hi-1;r=order[i];b=1<<r;old=L if side=='L' else R;new={};complete=True;localwork=0
        for m in old:
            for j in [None]+K[i]:
                if work>=work_cap or time.monotonic()-start>=seconds:complete=False;break
                work+=1;localwork+=1
                if side=='L':
                    if j is None:
                        if not m&b:continue
                        q=m^b
                    else:
                        if m&M[j]:continue
                        q=(m|M[j])^b
                else:
                    if j is None:q=m|b
                    else:
                        f=M[j]^b
                        if m&f!=f:continue
                        q=m^f
                    if q&~F[i]:continue
                assert not q&~F[i+1 if side=='L' else i]
                assert (q.bit_count()+(i+1 if side=='L' else i))%3==0
                generated+=1
                if not admitted(q,i+1 if side=='L' else i,side):continue
                if q in new:duplicates+=1
                else:new[q]=(m,j)
                if len(new)>state_cap:complete=False;break
            if not complete:break
        records.append(dict(side=side,index=i,complete=complete,attempts=localwork,states=len(new),masks=sorted(new) if complete else []))
        if not complete:blocked.add(side);continue
        peak=max(peak,len(new));blocked.clear()
        if side=='L':L=new;left.append(new);lo+=1
        else:R=new;right.append(new);hi-=1
    return dict(status=status,reason=reason,witness=W,policy=policy,mode=mode,affine=affine,order=order,pins=list(pins),stateCap=state_cap,workCap=work_cap,records=records,T=dict(live=len(A),rows=N,width=max(map(int.bit_count,F)),left=lo,right=hi,gap=hi-lo,work=work,generated=generated,duplicates=duplicates,peak=peak,leftStates=len(L),rightStates=len(R),affineTests=affineTests,affineRejected=affineRejected,basisColumns=basisColumns),seconds=time.monotonic()-start)

def verify(C,n,bank,z):
    # Independent set-based complete-layer receiver. Incomplete layer contents
    # are deliberately not retained or trusted. Original witness checked.
    S=list(map(set,C));B=set(bank);U=set(range(n));pins=z['pins']
    for j in pins:assert j in B and S[j]<=U;U-=S[j]
    A=[j for j in sorted(B) if S[j]<=U];o=z['order'];assert len(o)==len(U) and set(o)==U;pos={r:i for i,r in enumerate(o)};N=len(o)
    K=[[j for j in A if min(pos[r] for r in S[j])==i] for i in range(N)];F=[{r for j in A if min(pos[t] for t in S[j])<i for r in S[j] if pos[r]>=i} for i in range(N+1)]
    L={frozenset()};R={frozenset()};lo=0;hi=N;checks=0;complete=0;ac={};affineChecks=0
    def admissible(m,t,s):
        nonlocal affineChecks
        if not z.get('affine',False):return True
        key=(s,t)
        if key not in ac:
            # Independent low-pivot elimination. The transition replay stays set-based.
            D={}
            for L0 in (K[t:] if s=='L' else K[:t]):
                for j in L0:
                    v=bits(S[j])
                    while v and (v&-v) in D:v^=D[v&-v]
                    if v:D[v&-v]=v
            def reduce(v):
                q=0
                while v:
                    b=v&-v
                    if b in D:v^=D[b]
                    else:q^=b;v^=b
                return q
            ac[key]=[reduce(1<<r) for r in range(n)]
        v=(set(o[t:])-m) if s=='L' else set(o[:t])|m;affineChecks+=1;q=0
        for r in v:q^=ac[key][r]
        return not q
    for e in z['records']:
        s=e['side'];i=e['index'];assert lo<hi and i==(lo if s=='L' else hi-1);assert s in ('L','R')
        if not e['complete']:assert not e['masks'];continue
        r=o[i];old=L if s=='L' else R;new=set()
        for m in old:
            checks+=1+len(K[i])
            if s=='L':
                if r in m:new.add(m-{r})
                else:
                    for j in K[i]:
                        if not m&S[j]:new.add((m|S[j])-{r})
            else:
                q=m|{r}
                if q<=F[i]:new.add(q)
                for j in K[i]:
                    f=S[j]-{r}
                    if f<=m and m-f<=F[i]:new.add(m-f)
        new={m for m in new if admissible(m,i+1 if s=='L' else i,s)}
        assert checks<=z['workCap'];assert len(new)==e['states']<=z['stateCap'];assert {bits(m) for m in new}==set(e['masks']);assert all(m<=F[i+1 if s=='L' else i] for m in new);complete+=1
        if s=='L':L=new;lo+=1
        else:R=new;hi-=1
    assert (lo,hi)==(z['T']['left'],z['T']['right']);assert len(L)==z['T']['leftStates'] and len(R)==z['T']['rightStates'];assert max(map(len,F))==z['T']['width']
    if z['status']=='REFUSED':assert not L or not R or (lo==hi and not L&R);assert z['witness'] is None
    elif z['status']=='WITNESS':
        w=z['witness'];assert lo==hi and L&R and set(pins)<=set(w)<=B and len(w)==len(set(w));assert sorted(r for j in w for r in C[j])==list(range(n))
    else:assert z['status']=='UNKNOWN' and z['witness'] is None and L and R and lo<hi
    return dict(completeLayers=complete,transitionChecks=checks,affineChecks=affineChecks)

def controls():
    rng=random.Random(3692026);T=collections.Counter()
    for _ in range(300):
        n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,14))];B={j for j in range(len(C)) if rng.randrange(5)};full=[]
        for a in range(1<<len(C)):
            T['subsets']+=1;w=list(ids(a))
            if set(w)<=B and sorted(r for j in w for r in C[j])==list(range(n)):full.append(w)
        pins=[]
        if full and rng.randrange(2):pins=rng.sample(full[0],rng.randrange(len(full[0])+1))
        for p,m,f in itertools.product(('natural','greedy','rank'),('forward','bidi'),(False,True)):
            z=solve(C,n,B,pins,p,m,10000,1000000,3,f);v=verify(C,n,B,z);assert z['status']==('WITNESS' if full else 'REFUSED'),z;T['comparisons']+=1;T[z['status']]+=1;T.update(v)
            a=solve(C,n,B,pins,p,m,1,0,1,f);verify(C,n,B,a);assert a['status']=='UNKNOWN' or not z['order'];T['zeroWork']+=1
        T['sources']+=1
    return dict(T)

if __name__=='__main__':print(json.dumps(controls()))
