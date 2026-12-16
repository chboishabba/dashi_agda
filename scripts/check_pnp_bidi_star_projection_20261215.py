# Johl Brown / DASHI, ChatGPT-assisted. Classical GF(2) elimination and
# exact-one support consistency. Original conflict-neighbourhood pullback.
import json,random,time,sys
from pathlib import Path
from check_pnp_bidi_row_affine_contraction_20261215 import bits,ids
P=Path(__file__).resolve().parent

def contract(C,n,U,A,mode='pair',width=3,targets=None,source=None):
    """Return sound simultaneous deletions, or parity contradiction, with original certificates.
    width limits the number of second rows tried per candidate, not soundness.
    """
    M,fullpost=source if source is not None else ([bits(c) for c in C],[bits(j for j,c in enumerate(C) if r in c) for r in range(n)]);post=[p&A for p in fullpost]
    conf=[post[a]|post[b]|post[c] for a,b,c in C]
    T=dict(globalXors=0,readbackXors=0,starTests=0,pairTests=0,projectionXors=0,forms=0,starDeleted=0,pairDeleted=0)
    D={}
    for r in ids(U):
        v=post[r];p=1<<r
        while v and v.bit_length()-1 in D:
            w,q=D[v.bit_length()-1];v^=w;p^=q;T['globalXors']+=1
        if v:D[v.bit_length()-1]=(v,p)
        elif p.bit_count()%2:return A,[dict(kind='parity',normal=list(ids(p)))],T
    forms={j:(1<<j,0) for j in ids(A)}
    for j,(v,p) in sorted(D.items()):
        f=0
        for k in ids(v^(1<<j)):
            a,b=forms[k];f^=a;p^=b;T['readbackXors']+=1
        forms[j]=(f,p)
    def extend(K,mask,selected):
        # Restrict x to one on selected, zero on other mask members.
        # Each stored row has a free-coordinate form, original row provenance,
        # and a support in the explicitly assigned original columns.
        for h in ids(mask):
            f,p=forms[h];s=1<<h;T['forms']+=1
            while f and f.bit_length()-1 in K:
                g,q,v=K[f.bit_length()-1];f^=g;p^=q;s^=v;T['projectionXors']+=1
            if f:K[f.bit_length()-1]=(f,p,s)
            elif ((p.bit_count()^(s&selected).bit_count())&1):
                assert p and not p&~U
                return dict(normal=list(ids(p)),support=list(ids(s)))
        return None
    events=[];dead=0;charts={}
    for j in ids(A if targets is None else A&targets):
        T['starTests']+=1;K={};bad=extend(K,conf[j],1<<j)
        if bad:dead|=1<<j;events.append(dict(kind='star',j=j,**bad));T['starDeleted']+=1
        else:charts[j]=K
    if mode=='star':return dead,events,T
    # A partner which is star-infeasible is unavailable. To keep each pair
    # certificate independently scoped, still emit a two-pin contradiction
    # (or original overlap), rather than depend on order of batch deletions.
    for j,K in charts.items():
        # Select smallest remaining original payment domains first. A row
        # already paid by j is excluded. Each tested row is exhaustive.
        rows=sorted(ids(U&~M[j]),key=lambda r:((post[r]&~conf[j]).bit_count(),r))
        for r in rows[:width]:
            reasons=[];ok=False
            for k in ids(post[r]):
                if conf[j]>>k&1:reasons.append(dict(k=k,overlap=True));continue
                T['pairTests']+=1;bad=extend(K.copy(),conf[k]&~conf[j],(1<<j)|(1<<k))
                if bad is None:ok=True;break
                reasons.append(dict(k=k,**bad))
            if not ok:
                dead|=1<<j;events.append(dict(kind='pair',j=j,row=r,reasons=reasons));T['pairDeleted']+=1;break
    return dead,events,T

def verify(C,n,U,A,dead,events):
    # Independent original-set verifier; no Gaussian elimination/readback.
    S=list(map(set,C));U=set(ids(U));A=set(ids(A));P=[{j for j in A if r in S[j]} for r in range(n)];out=set();checks=0
    def parity(e,selected):
        nonlocal checks
        N=set(e['normal']);assert N and N<=U;v=set()
        for r in N:v^=P[r];checks+=len(P[r])
        assert v==set(e['support']);assert v<={k for k in A if any(S[k]&S[j] for j in selected)}
        assert len(N)%2!=len(v&selected)%2
    for e in events:
        if e['kind']=='parity':
            N=set(e['normal']);assert N<=U and len(N)%2;v=set()
            for r in N:v^=P[r];checks+=len(P[r])
            assert not v;out=A.copy();continue
        j=e['j'];assert j in A-out
        if e['kind']=='star':parity(e,{j})
        else:
            r=e['row'];assert r in U-S[j];assert {a['k'] for a in e['reasons']}==P[r];assert len(e['reasons'])==len(P[r])
            for a in e['reasons']:
                k=a['k']
                if a.get('overlap'):assert S[j]&S[k]
                else:assert not S[j]&S[k];parity(a,{j,k})
        out.add(j)
    assert out==set(ids(dead));return checks

def controls():
    rng=random.Random(3691597);T=dict(sources=0,subsets=0,starDeletions=0,pairDeletions=0,parityRefusals=0,checks=0)
    for _ in range(500):
        n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,14))];A=bits(j for j in range(len(C)) if rng.randrange(5));U=(1<<n)-1;supports=0
        for sub in range(1<<A.bit_count()):
            Y=[j for i,j in enumerate(ids(A)) if sub>>i&1];T['subsets']+=1
            if sorted(r for j in Y for r in C[j])==list(range(n)):supports|=bits(Y)
        dead,E,t=contract(C,n,U,A,width=n);assert not dead&supports;T['checks']+=verify(C,n,U,A,dead,E);T['sources']+=1;T['starDeletions']+=t['starDeleted'];T['pairDeletions']+=t['pairDeleted'];T['parityRefusals']+=sum(e['kind']=='parity' for e in E)
    return T
if __name__=='__main__':
    if sys.argv[1]=='test':print(json.dumps(controls()));sys.exit()
    z=json.loads((P/'negative.json').read_text());C=z['C'];n=z['n'];A=(1<<len(C))-1;U=(1<<n)-1
    for mode in ('star','pair'):
        d,e,t=contract(C,n,U,A,mode,n);print(json.dumps(dict(mode=mode,deleted=list(ids(d)),events=e,T=t,checks=verify(C,n,U,A,d,e))))
