import numpy as np
from itertools import product, permutations
from collections import Counter
T=(15,51,60,53)
for n in (2,3,4):
    m=n*n; N=n**6
    dims=Counter()
    for s in range(64):
        dims[m*sum(s&t==s for t in T)]+=(n-1)**s.bit_count()
    x=np.zeros((n,)*6,dtype=np.int64)
    for r,c in product(range(m),repeat=2):
        d=(r*n+r//n+c)%m
        x[(*divmod(r,n),*divmod(c,n),*divmod(d,n))]=1
    for seed in range(12):
        y=x.copy() if seed==0 else np.random.default_rng(seed).integers(0,2,(n,)*6,dtype=np.int64)
        z=m*y-1
        weights={}; classes=[0]*5
        for s in range(64):
            k=sum(s&t==s for t in T)
            if not k: continue
            marginal=z.sum(axis=tuple(i for i in range(6) if not s>>i&1))
            v=n**s.bit_count()*int((marginal*marginal).sum())
            w=v-sum(w0 for u,w0 in weights.items() if u&s==u)
            assert w>=0
            weights[s]=w; classes[k]+=w
        classes[0]=N*int((z*z).sum())-sum(classes)
        direct=sum(int(((y.sum(axis=tuple(i for i in range(6) if not t>>i&1))-1)**2).sum()) for t in T)
        assert sum(k*w for k,w in enumerate(classes))==m*N*direct
        if seed==0: assert direct==0 and not any(classes[1:])
    if n<=3:
        A=np.zeros((4*m*m,N),dtype=np.int64)
        for i,(r,c,d) in enumerate(product(range(m),repeat=3)):
            for q in (r*m+c,m*m+r*m+d,2*m*m+c*m+d,3*m*m+((r//n)*n+c//n)*m+d): A[q,i]=1
        ev=np.linalg.eigvalsh(A@A.T)
        actual=Counter(np.rint(ev).astype(int)); actual[0]+=N-len(ev)
        assert max(abs(ev-np.rint(ev)))<1e-8 and actual==dims
    print(n,dict(sorted(dims.items())), '12 exact Parseval controls')
print('PASS')
