"""Transport completed matching bounds to one original exterior admission.
An admitted candidate is necessary, never a promise of a productive gain.
"""
import collections,json,random,sys,time
from pathlib import Path
from check_pnp_bidi_mixed_owner_gain_20261215 import bits,ids,solve,verify
P=Path(__file__).resolve().parent

def normals(C):
    post={r:bits(j for j,c in enumerate(C) if r in c) for r in set(r for c in C for r in c)}
    return [bits(k for r in c for k in ids(post[r])) for c in C]

def filter_one(C,X,L,R,z,N=None):
    assert z['status']=='EXACT';V=bits(X)|bits(L)|bits(R);outside=((1<<len(C))-1)^V;n=len(z['best']);assert z['gain']==n-len(X);N=normals(C) if N is None else N;survive=0;leaves=0;ops=0
    # Only completed leaves at the incumbent bound can still allow n+1.
    for e in z['trace']:
        if e['kind']!='bound' or e['upper']<n:continue
        assert e['upper']==n;leaves+=1;dead=0;matched=0
        for j in ids(e['F']):dead|=N[j];ops+=1
        for j,k in e['matching']:
            matched|=(1<<j)|(1<<k);dead|=N[j]&N[k];ops+=1
        for j in ids(e['V']&~matched):dead|=N[j];ops+=1
        survive|=outside&~dead
    return survive,dict(outside=outside.bit_count(),survive=survive.bit_count(),leaves=leaves,blockOps=ops)

def verify_filter(C,X,L,R,z,survive):
    # Direct scalar matching count on every exterior candidate; independent
    # of bitset incidence transposition. Each completed branch is covered.
    S=list(map(set,C));V=set(X)|set(L)|set(R);n=len(z['best']);got=set();checks=0
    for j in set(range(len(C)))-V:
        for e in z['trace']:
            if e['kind']!='bound':continue
            checks+=1;f=set(ids(e['F']));v=set(ids(e['V']))
            if any(S[k]&S[j] for k in f):continue
            v={k for k in v if not S[k]&S[j]}
            if len(f)+len(v)-sum(a in v and b in v for a,b in e['matching'])>=n:got.add(j);break
    assert got==set(ids(survive));return checks

def controls():
    rng=random.Random(3691597);T=collections.Counter()
    for _ in range(300):
        n=rng.choice([6,9,12,15]);C=[rng.sample(range(n),3) for _ in range(rng.randrange(1,15))];g=[[],[],[]]
        for j in range(len(C)):
            a=g[rng.randrange(3)]
            if rng.randrange(3) and not any(set(C[j])&set(C[k]) for k in a):a.append(j)
        X,L,R=g;z=solve(C,X,L,R,10000,2);verify(C,X,L,R,z);s,t=filter_one(C,X,L,R,z);T.update(t);T['scalarChecks']+=verify_filter(C,X,L,R,z,s);T['sources']+=1
        V=set(X)|set(L)|set(R)
        for j in set(range(len(C)))-V:
            B=sorted(V|{j});opt=0
            for b in range(1<<len(B)):
                w=[r for i in ids(b) for r in C[B[i]]];T['subsets']+=1
                if len(w)==len(set(w)):opt=max(opt,len(w)//3)
            assert opt<=len(z['best']) or s>>j&1;T['queries']+=1;T['productive']+=opt>len(z['best'])
    return dict(T)

def actual(path):
    C=json.loads((path/'columns.json').read_text());X=json.loads((path/'incumbent.json').read_text());z=json.loads((P/'recombined.json').read_text());rr=json.loads((P/'recombined-retry.json').read_text());N=normals(C)
    for a in rr:z[a['index']]['run']=a['run'];z[a['index']]['replay']=a['replay']
    T=collections.Counter();out=[];t=time.monotonic();hist=collections.Counter()
    for i,e in enumerate(z):
        a=e['run'];assert a['status']=='EXACT' and len(a['best'])==63
        s,c=filter_one(C,X,e['L'],e['R'],a,N);T.update(c);T['banks']+=1;T['empty']+=not s;hist.update(ids(s));out.append(dict(index=i,survivors=list(ids(s)),T=c))
        # Independent scalar checker on fixed sample, spread over entire campaign.
        if i%127==0:T['scalarChecks']+=verify_filter(C,X,e['L'],e['R'],a,s);T['scalarBanks']+=1
    print('filter',json.dumps(dict(T,uniqueSurvivors=len(hist),seconds=time.monotonic()-t)),flush=True)
    # Try every survivor on banks with smallest nonempty domains until budget.
    # Exact optimize on original residual after fixing the new column.
    results=[];start=time.monotonic();best=63
    for e in sorted(out,key=lambda e:(len(e['survivors']),e['index'])):
        if not e['survivors']:continue
        i=e['index'];a=z[i]
        for j in e['survivors']:
            if time.monotonic()-start>=15 or len(results)>=2000:break
            w=[[k for k in g if not N[j]>>k&1] for g in (X,a['L'],a['R'])];q=solve(C,*w,512,.08);v=verify(C,*w,q);size=1+len(q['best']);best=max(best,size);T['tested']+=1;T['exactTests']+=q['status']=='EXACT';T['searchNodes']+=len(q['trace']);T['searchMatchingChecks']+=v['matchingChecks'];results.append(dict(index=i,column=j,run=q,replay=v))
            if size==64:
                W=sorted([j]+q['best']);assert sorted(r for k in W for r in C[k])==list(range(192));(P/'full-witness.json').write_text(json.dumps(W));break
        if time.monotonic()-start>=15 or len(results)>=2000 or best==64:break
    (P/'admission.json').write_text(json.dumps(dict(filters=out,tests=results,hist=hist,T=dict(T),best=best)));return dict(T,uniqueSurvivors=len(hist),best=best,seconds=time.monotonic()-t)
if __name__=='__main__':print(json.dumps(controls() if sys.argv[1]=='test' else actual(Path(sys.argv[1]))))
