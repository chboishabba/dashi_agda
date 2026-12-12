import numpy as np
from itertools import product,permutations
from collections import Counter
OBS=(15,51,60,53)
TERMS=Counter()
for subset in range(1,16):
    s=63
    for j,t in enumerate(OBS):
        if subset>>j&1:s&=t
    TERMS[s]+=1 if subset.bit_count()%2 else -1
TERMS={s:c for s,c in TERMS.items() if c}
assert len(TERMS)==11

def topo(n):
    m=n*n;N=m**3;A=np.zeros((4*m*m,N),dtype=np.int64);inc=[]
    for i,(r,c,d) in enumerate(product(range(m),repeat=3)):
        qs=[r*m+c,m*m+r*m+d,2*m*m+c*m+d,3*m*m+((r//n)*n+c//n)*m+d]
        A[qs,i]=1;inc.append(qs)
    return A,np.array(inc)

def projection(n,x):
    m=n*n;shape=(n,)*6;z=x.reshape(shape);w=np.zeros(4*m*m,dtype=np.int64);v=np.zeros(shape,dtype=np.int64)
    for s,c in TERMS.items():
        axes=tuple(j for j in range(6) if not s>>j&1)
        term=c*n**s.bit_count()*z.sum(axis=axes,keepdims=True)
        v+=term
        j=next(j for j,t in enumerate(OBS) if s&t==s)
        target=tuple(n if OBS[j]>>a&1 else 1 for a in range(6))
        w[j*m*m:(j+1)*m*m]+=np.broadcast_to(term,target).reshape(-1)
    return v.reshape(-1),w

def analyze(A,inc,live,fixed,n,rounds=24):
    m=n*n;N=m**3;scale=4096*m
    covered=A@fixed;uncovered=covered==0
    assert not np.any(covered>1) and not np.any(A[~uncovered][:,live])
    x=np.where(fixed,scale,np.where(live,scale//m,0)).astype(np.int64)
    for it in range(rounds):
        v,w=projection(n,x-scale//m)
        assert np.array_equal(A.T@w,v)
        w[~uncovered]=0
        a=w[inc].sum(axis=1);rhs=int(w.sum());lo=int(np.minimum(a[live],0).sum());hi=int(np.maximum(a[live],0).sum())
        if not lo<=rhs<=hi:return 'contradiction',None,it+1
        deductions=[]
        for i in np.flatnonzero(live):
            ai=int(a[i]);l=lo-min(ai,0);h=hi-max(ai,0)
            zero=l<=rhs<=h;one=l+ai<=rhs<=h+ai
            if zero!=one:deductions.append((i,one))
        if deductions:return 'forced',deductions,it+1
        raw=x-np.sign(v)*((np.abs(v)+N//2)//N)
        nx=np.where(fixed,scale,np.where(live,np.clip(raw,0,scale),0))
        y=np.zeros(N,dtype=np.int64)
        for cell in range(m*m):y[cell*m+int(np.argmax(nx[cell*m:(cell+1)*m]))]=1
        if np.all(A@y==1) and np.all(y[fixed]==1) and not np.any(y[~(fixed|live)]):return 'solution',y,it+1
        if np.array_equal(x,nx):break
        x=nx
    return 'stable',x,it+1

for n in [2,3,4]:
    A,inc=topo(n);N=n**6;rng=np.random.default_rng(369)
    for _ in range(8):
        z=rng.integers(-8,9,N,dtype=np.int64);v,w=projection(n,z);v2,_=projection(n,v)
        assert np.array_equal(v2,N*v) and not np.any(A@(N*z-v)) and np.array_equal(v,A.T@w)
    print(n,'8 exact idempotence, annihilation and row-weight checks')

A,inc=topo(2);ps=list(permutations(range(4)));sols=[]
for b in product(ps,repeat=4):
    y=np.zeros(64,dtype=np.int64)
    for r,c in product(range(4),repeat=2):y[(r*4+c)*4+b[r][c]]=1
    if np.all(A@y==1):sols.append(y)
sols=np.array(sols);assert len(sols)==288
rng=np.random.default_rng(369);counts=Counter()
for seed in range(512):
    source=sols[seed%288].astype(bool)
    fixed=source & (rng.random(64)<(seed%5)*.1)
    covered=A@fixed;live=(rng.random(64)<(.45+.006*(seed%80))) & ~fixed
    if seed%2==0:live|=source & ~fixed
    live &= ~np.any((covered>0)[inc],axis=1)
    expected=sols[np.all((sols==0)|(live|fixed),axis=1)&np.all((sols==1)|~fixed,axis=1)]
    kind,result,iterations=analyze(A,inc,live,fixed,2)
    counts[kind]+=1;counts['iterations']+=iterations
    if kind=='contradiction':assert len(expected)==0
    elif kind=='forced':
        for i,v in result:assert np.all(expected[:,i]==v)
        counts['coordinate_events']+=len(result)
        if len(expected):counts['feasible_forced']+=1
    elif kind=='solution':assert any(np.array_equal(result,s) for s in expected)
    counts['feasible']+=bool(len(expected))
print('512 masked/fixed controls',dict(counts))

A,inc=topo(3)
for name,puzzle in [('classic','530070000600195000098000060800060003400803001700020006060000280000419005000080079'),('hard','100007090030020008009600500005300900010080002600004000300000010040000007007000300')]:
    fixed=np.zeros(729,dtype=bool)
    for i,d in enumerate(puzzle):
        if d!='0':fixed[i*9+int(d)-1]=True
    live=~np.any(((A@fixed)>0)[inc],axis=1)
    rounds=forced=removed=0
    for j in range(200):
        kind,res,it=analyze(A,inc,live,fixed,3,64);rounds+=it
        if kind!='forced':break
        for i,val in res:
            if val:
                assert live[i] or fixed[i]
                fixed[i]=True;forced+=1
            else:
                assert not fixed[i];live[i]=False;removed+=1
        assert np.max(A@fixed)<=1
        live &= ~np.any(((A@fixed)>0)[inc],axis=1)
    print(name,kind,'calls',j+1,'rounds',rounds,'forced',forced,'removed',removed,'selected',int(fixed.sum()))
    if kind=='solution':print(''.join(str(int(i)%9+1) for i in np.flatnonzero(res)))
