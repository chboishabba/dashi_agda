"""Consumer-relative operation transport on the actual productive-fibre producer.
Exhaustive checks are test oracles, never acquisition inputs. No native clock.
"""
from itertools import product
from fractions import Fraction as Q
from random import Random
from collections import Counter
from check_pnp_conditional_autarky import ProductiveConstituents,productive_polarity,project,accepts
import json

def verify(F,n,i,rows,p):
    if p['status']!='PRODUCTIVE':return 0
    D=p['D'];S=tuple(sorted({abs(l)-1 for c in F if any(abs(l)-1 in D for l in c) for l in c}-set(D)))
    H=tuple(c for c in F if any(abs(l)-1 in D for l in c));hist={};checks=0
    for values in product((0,1),repeat=len(D)+len(S)):
        x=dict(zip(D+S,values))
        if not accepts(H,x):continue
        key=(tuple(x[j] for j in S),tuple(sum(r[j]*x[j] for j in D)%3 for r in rows))
        h=hist.setdefault(key,[0,0]);h[x[i]]+=1
        if 'constituent' in p and x[i]!=p['bit']:
            c=p['constituent'];ok=False
            for m in c['masks']:
                y=dict(x)
                for j,v in enumerate(c['roles']):
                    if m>>j&1:y[v]^=1
                if y[i]==p['bit'] and accepts(H,y) and all(y[v]==x[v] for v in S) and all(sum(r[v]*(x[v]-y[v]) for v in D)%3==0 for r in rows):ok=True;break
            assert ok,'constituent replay'
            checks+=1
    assert hist and all(Q(h[p['bit']],sum(h))>=Q(*p['ratio']) for h in hist.values())
    return checks

def dense():
    # Same literal source generator and original six digests as the existing
    # check_pnp_productive_polarity_campaign.dense_campaign. Test the retained
    # guard prefix at the first free coordinate, NOT a new dense surrogate.
    seed=1342026
    def rnd(n):
        nonlocal seed
        seed=(1664525*seed+1013904223)&0xffffffff
        return (seed>>8)%n
    digests=[4169101407,1698613891,1533310347,3157614702,2045547640,1531585962];out=[]
    bank=ProductiveConstituents()
    for k in (40,48,64):
        for t in range(2):
            T=[(i,k+i,2*k+i) for i in range(k)];seen=set(T)
            while len(T)<6*k:
                c=(rnd(k),k+rnd(k),2*k+rnd(k))
                if c not in seen:seen.add(c);T.append(c)
            for i in range(len(T)-1,0,-1):
                j=rnd(i+1);T[i],T[j]=T[j],T[i]
            C=[[] for _ in range(3*k)]
            for j,tr in enumerate(T):
                for v in tr:C[v].append(j+2)
            F=[(1,)]
            for R in C:
                c=(-1,*R);F.append(c);F.extend((-a,-b) for i,a in enumerate(c) for b in c[i+1:])
            h=2166136261
            for c in F:
                for x in (*c,0):h=((h^x)*16777619)&0xffffffff
            assert h==digests[len(out)]
            F=tuple(F);n=len(T)+1
            a=productive_polarity(F,n,1,(),200000)
            b=productive_polarity(F,n,1,(),200000,constituents=bank)
            assert a['status']==b['status']=='UNKNOWN'
            out.append(dict(k=k,t=t,digest=h,plain=a['used'],bank=b['used'],status=b['status']))
    return out

def campaign():
    rng=Random(3691213);bank=ProductiveConstituents();independent=ProductiveConstituents(capacity=0);C=Counter()
    for case in range(600):
        n=rng.randrange(2,9);i=rng.randrange(n)
        F=tuple(tuple((j+1)*rng.choice((-1,1)) for j in rng.sample(range(n),rng.randrange(min(n,4)+1))) for _ in range(rng.randrange(10)))
        A=tuple(tuple(rng.randrange(3) for _ in range(n)) for _ in range(case%3));t=tuple(rng.randrange(3) for _ in A)
        S=[x for x in product((0,1),repeat=n) if accepts(F,x) and all(sum(a*b for a,b in zip(r,x))%3==v for r,v in zip(A,t))]
        C['assignments']+=1<<n;C['inhabited']+=bool(S);C['sources']+=1
        for name,op in [('hist',None),('independent',independent),('shared',bank)]:
            p=productive_polarity(F,n,i,A,200000,constituents=op);assert p['used']<=200000
            C[name+'_work']+=p['used'];C[name+'_'+p['status']]+=1
            if p['status']=='EMPTY':assert not S
            if p['status']=='PRODUCTIVE':
                assert sum(x[i]==p['bit'] for x in S)>=Q(*p['ratio'])*len(S)
                C['repair_points']+=verify(F,n,i,A,p)
            for cap in (0,1,17):
                q=productive_polarity(F,n,i,A,cap,constituents=op);assert q['used']<=cap;C['cap_checks']+=1
    # A shared operation is accepted even when the full productive set changes.
    # It is NOT sufficient to key on arity or share a bit without checking.
    a=ProductiveConstituents();F=((1,2),(-1,-2));G=F+((-3,-1),(3,))
    p=productive_polarity(F,2,0,(),200000,constituents=a)
    q=productive_polarity(G,3,0,(),200000,constituents=a)
    assert p['constituent']['masks']==q['constituent']['masks']==(3,) and q['constituent']['origin']=='transport'
    assert {x[0] for x in product((0,1),repeat=2) if accepts(F,x)}=={0,1}
    assert {x[0] for x in product((0,1),repeat=3) if accepts(G,x)}=={0}
    # Same roles but one old mask is inadequate. Refine the operation, not the
    # complete observation. The two masks cover different boundary sections.
    H=((-2,1),(-1,-3,2),(-1,3,-2));r=productive_polarity(H,3,0,(),200000,constituents=a)
    assert r['constituent']['masks']==(1,3) and a.stats['rejected']>0
    verify(H,3,0,(),r)
    # A retained signed operation must NOT erase affine differences.
    J=((1,1),);bad=productive_polarity(F,2,0,J,200000,constituents=a)
    # xor swap preserves x+y on the exact-one chart.
    assert bad['status']=='PRODUCTIVE';verify(F,2,0,J,bad)
    K=((1,0),);bad=productive_polarity(F,2,0,K,200000,constituents=a)
    assert bad['status']=='UNKNOWN'
    # Pairwise feasible XOR seams can be globally impossible. No full-source
    # witness is licensed by a local PRODUCTIVE receipt.
    triangle=((1,2),(-1,-2),(2,3),(-2,-3),(1,3),(-1,-3))
    assert not any(accepts(triangle,x) for x in product((0,1),repeat=3))
    verify(triangle,3,0,(),productive_polarity(triangle,3,0,(),200000,constituents=a))
    return dict(random=dict(C),bank=bank.stats,independent=independent.stats,inventory=len(bank.bank),collision=dict(first=p,restricted=q,refined=r),dense=dense())

if __name__=='__main__':print(json.dumps(campaign(),sort_keys=True))
