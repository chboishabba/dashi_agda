"""Collective loss of matching blocks under original exterior admissions.
A leaf's matched pairs and unmatched singletons are capacity-one blocks.
Charge a block once iff ALL its vertices are killed by the common payment.
"""
import collections,itertools,json,random,time,sys
from pathlib import Path
from check_pnp_bidi_mixed_owner_gain_20261215 import bits,ids,solve,verify
from check_pnp_bidi_mixed_owner_admission_20261215 import normals,filter_one
P=Path(__file__).resolve().parent

def pair_filter(C,X,L,R,z,target,N=None):
    assert z['status']=='EXACT';N=normals(C) if N is None else N
    V=bits(X)|bits(L)|bits(R);outside=((1<<len(C))-1)^V;out={j:0 for j in ids(outside)};T=collections.Counter()
    for e in z['trace']:
        if e['kind']!='bound':continue
        allowance=e['upper']+2-target
        if allowance<0:continue
        pairs=e['matching'];single=list(ids(e['V']&~bits(j for p in pairs for j in p)));fixed=0
        for h in ids(e['F']):fixed|=N[h]
        T['leaves']+=1
        for j in ids(outside&~fixed):
            possible=outside&~fixed&~N[j]&~((1<<(j+1))-1)
            if not possible:continue
            hit=N[j];lost=0;triggers=[]
            for h in single:
                if hit>>h&1:lost+=1
                else:triggers.append(N[h])
            for h,k in pairs:
                a=hit>>h&1;b=hit>>k&1
                if a and b:lost+=1
                elif a:triggers.append(N[k])
                elif b:triggers.append(N[h])
                else:triggers.append(N[h]&N[k])
            rem=allowance-lost;T['blockChecks']+=len(single)+len(pairs)
            if rem<0:continue
            D=[possible]+[0]*(rem+1)
            for h in triggers:
                for q in range(rem+1,0,-1):D[q]|=D[q-1]&h
            out[j]|=possible&~D[-1];T['thresholdUpdates']+=len(triggers)*(rem+1)
    T['candidates']=sum((outside&~N[j]&~((1<<(j+1))-1)).bit_count() for j in ids(outside));T['survive']=sum(v.bit_count() for v in out.values())
    return {j:v for j,v in out.items() if v},dict(T)

def scalar(C,X,L,R,z,target,out,step=1):
    S=list(map(set,C));V=set(X)|set(L)|set(R);O=sorted(set(range(len(C)))-V);checks=0;tested=0
    for i,(j,k) in enumerate(itertools.combinations(O,2)):
        if i%step or S[j]&S[k]:continue
        pay=S[j]|S[k];ok=False;tested+=1
        for e in z['trace']:
            if e['kind']!='bound':continue
            checks+=1
            if any(S[h]&pay for h in ids(e['F'])):continue
            v={h for h in ids(e['V']) if not S[h]&pay}
            if e['F'].bit_count()+len(v)-sum(a in v and b in v for a,b in e['matching'])+2>=target:ok=True;break
        assert ok==bool(out.get(j,0)>>k&1)
    return checks,tested

def controls():
    rng=random.Random(36985);T=collections.Counter()
    for _ in range(180):
        n=rng.choice([6,9,12,15]);C=[rng.sample(range(n),3) for _ in range(rng.randrange(3,13))];g=[[],[],[]]
        for j in range(len(C)):
            a=g[rng.randrange(3)]
            if rng.randrange(2) and not any(set(C[j])&set(C[k]) for k in a):a.append(j)
        X,L,R=g;z=solve(C,*g,10000,2);verify(C,*g,z);target=len(z['best'])+1;out,t=pair_filter(C,*g,z,target);T.update(t);a,b=scalar(C,*g,z,target,out);T['scalarChecks']+=a;T['scalarPairs']+=b;T['sources']+=1
        O=sorted(set(range(len(C)))-set(X+L+R));N=normals(C)
        for j,k in itertools.combinations(O,2):
            if N[j]>>k&1:continue
            B=[h for h in X+L+R if not (N[j]|N[k])>>h&1];opt=0
            for b in range(1<<len(B)):
                w=[r for i in ids(b) for r in C[B[i]]];T['subsets']+=1
                if len(w)==len(set(w)):opt=max(opt,len(w)//3)
            assert opt+2<target or out.get(j,0)>>k&1;T['productive']+=opt+2>=target;T['queries']+=1
    # A real original source where neither singleton admission gains, but
    # the two exterior triples together achieve the full two-column cover.
    C=[[0,1,3],[0,1,2],[3,4,5]];X=[0];L=[];R=[]
    z=solve(C,X,L,R);verify(C,X,L,R,z);assert len(z['best'])==1
    for j in (1,2):assert len(solve(C,X,[j],[])['best'])==1
    out,_=pair_filter(C,X,L,R,z,2);assert out=={1:1<<2}
    assert sorted(C[1]+C[2])==list(range(6))
    # An actual matched conflict pair whose endpoints are killed separately.
    C=[[0,1,2],[2,3,4],[0,5,6],[3,7,8]];N=normals(C)
    assert not N[2]>>3&1
    assert (N[2]&3,N[3]&3,(N[2]|N[3])&3)==(1,2,3)
    T['strictOriginalControls']=2
    for a,b,c,d in itertools.product((False,True),repeat=4):
        l=a and b;r=c and d;j=(a or c) and (b or d)
        shared=l and r;cross=j and not l and not r
        assert int(j)+int(shared)==int(l)+int(r)+int(cross)
        T['chargeIdentities']+=1
    return dict(T)

def actual():
    C=json.loads((P/'columns.json').read_text());X=json.loads((P/'incumbent.json').read_text());z=json.loads((P/'recombined.json').read_text());a=json.loads((P/'admission.json').read_text());N=normals(C)
    h=2166136261
    for c in C:
        for r in c:h=((h^r)*16777619)&0xffffffff
    assert h==2953556593
    for q in json.loads((P/'recombined-retry.json').read_text()):z[q['index']]['run']=q['run']
    done=collections.defaultdict(set);T=collections.Counter();start=time.monotonic()
    for q in a['tests']:
        i=q['index'];j=q['column'];e=z[i];w=[[k for k in g if not N[j]>>k&1] for g in (X,e['L'],e['R'])];verify(C,*w,q['run']);T['singletonReplays']+=1
        if q['run']['status']=='EXACT' and len(q['run']['best'])+1<=63:done[i].add(j)
    out=[]
    for f in a['filters']:
        i=f['index']
        if not set(f['survivors'])<=done[i]:continue
        e=z[i];assert e['run']['status']=='EXACT' and len(e['run']['best'])==63
        verify(C,X,e['L'],e['R'],e['run']);ss,_=filter_one(C,X,e['L'],e['R'],e['run'],N);assert set(ids(ss))==set(f['survivors'])
        s,t=pair_filter(C,X,e['L'],e['R'],e['run'],64,N);T.update(t);T['banks']+=1;T['empty']+=not s
        out.append(dict(index=i,survivors={str(j):v for j,v in s.items()},T=t))
        if len(out)%17==1:
            v,k=scalar(C,X,e['L'],e['R'],e['run'],64,s,257);T['scalarChecks']+=v;T['scalarPairs']+=k
        if time.monotonic()-start>65:break
    print('filter',json.dumps(dict(T,seconds=time.monotonic()-start)),flush=True)
    tests=[];start2=time.monotonic();best=63
    for f in sorted(out,key=lambda q:(q['T']['survive'],q['index'])):
        e=z[f['index']]
        for j,v in f['survivors'].items():
            j=int(j)
            for k in ids(v):
                if len(tests)>=1000 or time.monotonic()-start2>12:break
                w=[[h for h in g if not (N[j]|N[k])>>h&1] for g in (X,e['L'],e['R'])];q=solve(C,*w,512,.08);v0=verify(C,*w,q);size=2+len(q['best']);best=max(best,size);T['tested']+=1;T['exactTests']+=q['status']=='EXACT';T['searchNodes']+=len(q['trace']);T['searchMatchingChecks']+=v0['matchingChecks'];tests.append(dict(index=f['index'],pair=[j,k],run=q,replay=v0))
                if size==64:
                    W=sorted([j,k]+q['best']);assert sorted(r for h in W for r in C[h])==list(range(192));(P/'pair-full-witness.json').write_text(json.dumps(W));break
            if len(tests)>=1000 or time.monotonic()-start2>12 or best==64:break
        if len(tests)>=1000 or time.monotonic()-start2>12 or best==64:break
    (P/'collective-admission.json').write_text(json.dumps(dict(filters=out,tests=tests,T=dict(T),best=best)))
    return dict(T,best=best,seconds=time.monotonic()-start)
if __name__=='__main__':print(json.dumps(controls() if sys.argv[1]=='test' else actual()))
