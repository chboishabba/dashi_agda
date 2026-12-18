"""Original three-packing gain: condition mixed incumbent owners; bipartite bound.
Exact only on supplied union. No global refusal or polynomial acquisition claim.
"""
import collections,itertools,json,random,time,sys
from pathlib import Path
P=Path(__file__).resolve().parent

def bits(xs):return sum(1<<x for x in set(xs))
def ids(b):
    while b:
        x=b&-b;yield x.bit_length()-1;b^=x

def graph(C,X,L,R):
    S=list(map(set,C));X=set(X);L=set(L)-X;R=set(R)-X
    # L and R must be distinct original banks.
    assert not L&R
    for W in (X,L,R):assert len(set().union(*(S[j] for j in W)))==3*len(W)
    V=X|L|R;N={j:bits(k for k in V if k!=j and S[j]&S[k]) for j in V};return bits(X),bits(L),bits(R),N

def match_bound(V,L,R,N):
    # Relax exactly mixed-owner edges to its smaller neighbour class.
    A=L&V;B=R&V;X=V&~(L|R);mixed=[]
    for j in ids(X):
        l=(N[j]&A).bit_count();r=(N[j]&B).bit_count()
        if l and r:mixed.append(j)
        if l>=r:B|=1<<j
        else:A|=1<<j
    # All original edges between chosen sides retained. Original X independent.
    mate={}
    def aug(j,seen):
        for k in ids(N[j]&B):
            if k in seen:continue
            seen.add(k)
            if k not in mate or aug(mate[k],seen):mate[k]=j;return True
        return False
    for j in ids(A):aug(j,set())
    leftmate={j:k for k,j in mate.items()};Z=A&~bits(leftmate);todo=list(ids(Z));T=0
    for j in todo:
        for k in ids(N[j]&B&~T):
            if leftmate.get(j)==k:continue
            T|=1<<k
            if k in mate and not Z>>mate[k]&1:Z|=1<<mate[k];todo.append(mate[k])
    I=Z|(B&~T);assert I.bit_count()==V.bit_count()-len(mate)
    assert all(not N[j]&I&B for j in ids(I&A))
    return A,B,I,sorted([[j,k] for k,j in mate.items()]),mixed

def solve(C,X,L,R,cap=256,seconds=1):
    start=time.monotonic();X,L,R,N=graph(C,X,L,R);V=X|L|R;best=X;trace=[];T=collections.Counter();rootMixed=sum(bool(N[j]&L and N[j]&R) for j in ids(X))
    def go(V,F):
        nonlocal best
        if len(trace)>=cap or time.monotonic()-start>=seconds:return None,False
        a,b,I,M,mixed=match_bound(V,L,R,N);i=len(trace);e=dict(V=V,F=F,A=a,B=b,I=I,matching=M,children=[]);trace.append(e);T['matchingEdges']+=len(M);T['mixedVisits']+=len(mixed)
        upper=F.bit_count()+I.bit_count();e['upper']=upper
        # A valid lower bound by dropping all offending incumbent owners.
        J=I
        for j in ids(I&X):
            if N[j]&I:J&=~(1<<j)
        W=F|J;assert all(not N[j]&W for j in ids(W))
        if W.bit_count()>best.bit_count():best=W;T['improvements']+=1
        if upper<=best.bit_count():e['kind']='bound';e['atMost']=best.bit_count();return i,True
        bad=[j for j in ids(I&X) if N[j]&I];assert bad
        # A mixed owner present in the relaxed optimum with omitted conflict.
        j=max(bad,key=lambda j:((N[j]&I).bit_count(),(N[j]&V).bit_count(),-j));e['kind']='split';e['pivot']=j
        for v,f in ((V&~(1<<j),F),(V&~((1<<j)|N[j]),F|1<<j)):
            k,done=go(v,f)
            if k is not None:e['children'].append(k)
            if not done:return i,False
        return i,True
    root,done=go(V,0);return dict(status='EXACT' if done else 'UNKNOWN',best=list(ids(best)),gain=best.bit_count()-X.bit_count(),rootMixed=rootMixed,rootUpper=trace[0]['upper'] if trace else V.bit_count(),trace=trace,T=dict(T),seconds=time.monotonic()-start)

def verify(C,X,L,R,z):
    # Independent original sets, matching upper bounds (no optimizer replay).
    S=list(map(set,C));X=set(X);L=set(L)-X;R=set(R)-X;V=X|L|R;W=set(z['best']);assert W<=V and len(W)==len(z['best']) and len(W)>=len(X);assert len(set().union(*(S[j] for j in W)))==3*len(W);assert z['gain']==len(W)-len(X)
    tr=z['trace'];seen=set();checks=0
    def walk(i,v,f):
        nonlocal checks
        assert i not in seen;seen.add(i);e=tr[i];assert set(ids(e['V']))==v and set(ids(e['F']))==f;a=set(ids(e['A']));b=set(ids(e['B']));I=set(ids(e['I']));assert not a&b and a|b==v and I<=v
        used=set()
        for j,k in e['matching']:
            assert j in a and k in b and j not in used and k not in used and S[j]&S[k];used.update((j,k));checks+=1
        assert e['upper']==len(f)+len(v)-len(used)//2==len(f)+len(I)
        assert all(not S[j]&S[k] for j in I&a for k in I&b)
        if e['kind']=='bound':assert e['upper']<=e['atMost']<=len(W) and not e['children'];return True
        j=e['pivot'];assert j in v&X;ch=e['children'];assert len(ch)<=2;scopes=[(v-{j},f),(v-{j}-{k for k in v if S[k]&S[j]},f|{j})];complete=True
        for k,(vv,ff) in zip(ch,scopes):
            assert complete
            complete=walk(k,vv,ff)
        return complete and len(ch)==2
    if tr:
        complete=walk(0,V,set());assert complete==(z['status']=='EXACT');assert len(seen)==len(tr)
    else:assert z['status']=='UNKNOWN'
    return dict(linked=len(seen),matchingChecks=checks)

def controls():
    rng=random.Random(369);T=collections.Counter()
    for _ in range(300):
        n=rng.choice([6,9,12,15]);C=[rng.sample(range(n),3) for _ in range(rng.randrange(1,15))];groups=[[],[],[]]
        for j in range(len(C)):
            g=groups[rng.randrange(3)]
            if not any(set(C[j])&set(C[k]) for k in g):g.append(j)
        X,L,R=groups;V=X+L+R;opt=0
        for b in range(1<<len(V)):
            W=[V[i] for i in ids(b)];p=[r for j in W for r in C[j]];T['subsets']+=1
            if len(p)==len(set(p)):opt=max(opt,len(W))
        z=solve(C,X,L,R,10000,3);v=verify(C,X,L,R,z);assert z['status']=='EXACT' and len(z['best'])==opt;T['comparisons']+=1;T.update(v);T['positive']+=z['gain']>0
        z=solve(C,X,L,R,0);verify(C,X,L,R,z);assert z['status']=='UNKNOWN';T['zeroCaps']+=1
    return dict(T)

def campaign(path,recombine=False):
    # The paired receiver's original witness/refusal trace is independently
    # replayed before reuse. Only full-source root pairs are considered here.
    sys.path.insert(0,str(path));from check_pnp_bidi_paired_boundary_20261215 import replay
    C=json.loads((path/'columns.json').read_text());X=json.loads((path/'incumbent.json').read_text());h=2166136261
    for c in C:
        for r in c:h=((h^r)*16777619)&0xffffffff
    assert h==2953556593
    pairs={};T=collections.Counter()
    for p in sorted(path.glob('paired-full-*.json')):
        z=json.loads(p.read_text());replay(C,192,z);pool=[set(),set()]
        for e in z['trace']:
            W=[]
            for q in e['steps']:
                if q['kind']=='reuse-witness':W.append(q['w'])
                elif q['kind']=='query':
                    a=z['proof'][q['proof']]['run']
                    if a['status']=='WITNESS':W.append(a['result'])
            if len(W)==2:
                for i,w in enumerate(W):pool[i].add(tuple(sorted(w)))
                key=tuple(tuple(sorted(w)) for w in W);pairs.setdefault(key,dict(file=p.name,a=e['a'],b=e['b']));T['pairs']+=1
        if recombine:
            for key in itertools.product(*[sorted(g) for g in pool]):pairs.setdefault(key,dict(file=p.name,recombined=True))
    out=[];start=time.monotonic()
    for (L,R),info in pairs.items():
        if time.monotonic()-start>30:break
        z=solve(C,X,L,R,4096 if not recombine else 256,.5 if not recombine else .1);v=verify(C,X,L,R,z);out.append(dict(L=L,R=R,source=info,run=z,replay=v));T[z['status']]+=1;T.update(v);T['positive']+=z['gain']>0;T['nodes']+=len(z['trace']);T['rootUpperAbove63']+=z['rootUpper']>63
        if len(z['best'])==64:break
    (P/('recombined.json' if recombine else 'actual.json')).write_text(json.dumps(out));return dict(T,uniquePairs=len(pairs),visited=len(out),best=max((len(e['run']['best']) for e in out),default=len(X)),seconds=time.monotonic()-start)
if __name__=='__main__':print(json.dumps(controls() if sys.argv[1]=='test' else campaign(Path(sys.argv[1]),len(sys.argv)>2)))
