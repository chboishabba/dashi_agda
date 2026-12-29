"""Affine dimension and exact interface controls, no polynomial width assumption."""
import collections,json,itertools
from check_pnp_bidi_row_interface_20261215 import *

def profile(C,n,bank,pins,policy):
    M,U,A,o,K,F=chart(C,n,bank,pins,policy);N=len(o);D=basis(M[j] for j in A);rank=len(D);consistent=not remainder(U,D)
    L=[0];R=[0]*(N+1);d={}
    def add(v):
        while v and v.bit_length()-1 in d:v^=d[v.bit_length()-1]
        if v:d[v.bit_length()-1]=v
    for group in K:
        for j in group:add(M[j])
        L.append(len(d))
    d={}
    for i in range(N-1,-1,-1):
        for j in K[i]:add(M[j])
        R[i]=len(d)
    dim=[a+b-rank for a,b in zip(L,R)];width=[f.bit_count() for f in F];assert all(0<=d<=w for d,w in zip(dim,width))
    # Independent low-pivot rank at every cut, and target consistency.
    def low(cols):
        D={}
        for j in cols:
            v=M[j]
            while v and (v&-v) in D:v^=D[v&-v]
            if v:D[v&-v]=v
        return D
    for t in range(N+1):assert L[t]==len(low(j for g in K[:t] for j in g)) and R[t]==len(low(j for g in K[t:] for j in g))
    d=low(A);v=U
    while v and (v&-v) in d:v^=d[v&-v]
    assert consistent==(not v) and rank==len(d)
    return dict(rows=N,rank=rank,consistent=consistent,width=width,dimension=dim,maxWidth=max(width),maxDimension=max(dim))

def run():
    out={};C=json.loads((P/'columns.json').read_text());d=json.loads((P/'conditioned.json').read_text())
    for tag,B,Y in [('full',range(len(C)),[]),('conditioned',d['bank'],d['pins'])]:
        for policy in ('natural','greedy','rank'):out[tag+'-'+policy]=profile(C,192,B,Y,policy)
    cycles=[]
    for n in (6,12,24,48,96,192,384):
        C=[[j,(j+1)%n,(j+2)%n] for j in range(n)];p=profile(C,n,range(n),[],'natural');z=solve(C,n,range(n),(),'natural','bidi',16,100000,3,True);verify(C,n,range(n),z);assert z['status']=='WITNESS';cycles.append(dict(n=n,width=p['maxWidth'],dim=p['maxDimension'],T=z['T']))
    # Independent six-row blocks, every 3-subset present, 10 full covers per block.
    # Distinct original histories merge at the empty shared interface.
    C=[list(c) for i in range(12) for c in itertools.combinations(range(6*i,6*i+6),3)];z=solve(C,72,range(len(C)),(),'natural','forward',128,100000,3,True);verify(C,72,range(len(C)),z);assert z['status']=='WITNESS' and z['T']['duplicates']>=108
    out['cycles']=cycles;out['independentBlocks']=z['T'];cubic=[]
    # Connected cubic bipartite incidence: ring matching shifts + a third
    # disjoint permuted matching; original rows are graph edges.
    rng=random.Random(369)
    for k in (16,32,64):
        for _ in range(10000):
            perm=list(range(k));rng.shuffle(perm)
            if all(perm[i] not in (i,(i+1)%k) for i in range(k)):break
        else:raise AssertionError('matching')
        C=[[] for _ in range(2*k)];r=0
        for i in range(k):
            for j in (i,(i+1)%k,perm[i]):C[i].append(r);C[k+j].append(r);r+=1
        p=profile(C,r,range(len(C)),[],'natural');assert p['maxDimension']==1 and p['rank']==2*k-1
        z=solve(C,r,range(len(C)),(),'natural','bidi',8,100000,3,True);verify(C,r,range(len(C)),z);assert z['status']=='WITNESS';assert z['T']['peak']<=2
        cubic.append(dict(rows=r,columns=len(C),width=p['maxWidth'],dim=p['maxDimension'],T=z['T']))
    out['cubicBipartite']=cubic;(P/'rank-profile.json').write_text(json.dumps(out));return {k:({a:v[a] for a in ('rows','rank','consistent','maxWidth','maxDimension')} if 'width' in v and isinstance(v['width'],list) else v) if isinstance(v,dict) else v for k,v in out.items()}
if __name__=='__main__':print(json.dumps(run()))
