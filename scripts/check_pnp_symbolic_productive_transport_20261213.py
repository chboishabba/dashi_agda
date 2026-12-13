"""Original CNF/F3 attachment without boundary-table materialisation.
Independent enumeration is an acceptance oracle, never an acquisition input.
"""
from itertools import product
from fractions import Fraction as Q
from random import Random
from check_pnp_conditional_autarky import ProductiveConstituents, productive_polarity, guarded_repair, accepts
import json


def check_local(F, rows, p):
    D=p['D'];S=p['S'];H=tuple(c for c in F if any(abs(l)-1 in D for l in c));hist={};checks=0
    for values in product((0,1),repeat=len(D)+len(S)):
        x=dict(zip(D+S,values))
        if not accepts(H,x):continue
        key=(tuple(x[v] for v in S),tuple(sum(r[v]*x[v] for v in D)%3 for r in rows))
        h=hist.setdefault(key,[0,0]);h[x[p['constituent']['roles'][0]]]+=1
        if x[p['constituent']['roles'][0]]!=p['bit']:
            good=False
            for mask in p['constituent']['masks']:
                y=dict(x)
                for j,v in enumerate(p['constituent']['roles']):
                    if mask>>j&1:y[v]^=1
                if accepts(H,y) and y[p['constituent']['roles'][0]]==p['bit'] and all(y[v]==x[v] for v in S) and all(sum(r[v]*(x[v]-y[v]) for v in D)%3==0 for r in rows):good=True;break
            assert good
            checks+=1
    assert all(Q(h[p['bit']],sum(h))>=Q(*p['ratio']) for h in hist.values())
    return checks


def campaign():
    rng=Random(369141);bank=ProductiveConstituents(symbolic_cap=20000,patch_cap=50000)
    oldbank=ProductiveConstituents(patch_cap=50000)
    stats=dict(sources=0,assignments=0,inhabited=0,old_productive=0,new_productive=0,extra=0,extra_inhabited=0,lost=0,old_work=0,new_work=0,symbolic_attachments=0,split_attachments=0,repair_checks=0,cap_checks=0)
    for case in range(600):
        n=rng.randrange(4,10);i=rng.randrange(n)
        F=tuple(tuple((j+1)*rng.choice((-1,1)) for j in rng.sample(range(n),rng.randrange(min(n,4)+1))) for _ in range(rng.randrange(3,12)))
        rows=tuple(tuple(rng.randrange(3) for _ in range(n)) for _ in range(case%3));t=tuple(rng.randrange(3) for _ in rows)
        S=[x for x in product((0,1),repeat=n) if accepts(F,x) and all(sum(a*b for a,b in zip(r,x))%3==v for r,v in zip(rows,t))]
        stats['sources']+=1;stats['assignments']+=1<<n;stats['inhabited']+=bool(S)
        a=productive_polarity(F,n,i,rows,200000,width=2,constituents=oldbank)
        b=productive_polarity(F,n,i,rows,200000,width=2,constituents=bank)
        for name,p in [('old',a),('new',b)]:
            assert p['used']<=200000
            stats[name+'_work']+=p['used'];stats[name+'_productive']+=p['status']=='PRODUCTIVE'
            if p['status']=='EMPTY':assert not S
            if p['status']=='PRODUCTIVE':assert sum(x[i]==p['bit'] for x in S)>=Q(*p['ratio'])*len(S)
        stats['extra']+=a['status']=='UNKNOWN' and b['status']=='PRODUCTIVE'
        stats['extra_inhabited']+=bool(S) and a['status']=='UNKNOWN' and b['status']=='PRODUCTIVE'
        stats['lost']+=a['status']=='PRODUCTIVE' and b['status']!='PRODUCTIVE'
        if b.get('constituent',{}).get('method')=='guarded-clause':
            stats['symbolic_attachments']+=1;stats['repair_checks']+=check_local(F,rows,b)
            stats['split_attachments']+=b['constituent']['split'] is not None
        for cap in (0,1,17,100):
            p=productive_polarity(F,n,i,rows,cap,width=2,constituents=bank);assert p['used']<=cap;stats['cap_checks']+=1
    # The SAME retained operation is attached to different role addresses,
    # boundary clauses and productive-child sets. Nonzero affine change refuses.
    wide=[];shared=ProductiveConstituents(symbolic_cap=200000,patch_cap=200000)
    for n in (8,16,32,64,128,256):
        F=((1,2),(-1,-2))+tuple(c for j in range(3,n+1,2) if j+1<=n for c in ((-1,j,j+1),(-2,j,j+1)))
        # Exterior coupling makes the full relation connected; all-ones
        # exterior is an independently checkable witness for either phase.
        F+=tuple((-j,j+2) for j in range(3,n-1))
        A=(tuple(1 if j<2 else 0 for j in range(n)),)
        a=productive_polarity(F,n,0,A,1000000,width=4,constituents=ProductiveConstituents(patch_cap=200000))
        b=productive_polarity(F,n,0,A,1000000,width=4,constituents=ProductiveConstituents(capacity=0,symbolic_cap=200000,patch_cap=200000))
        c=productive_polarity(F,n,0,A,1000000,width=4,constituents=shared)
        assert a['status']=='UNKNOWN' and b['status']==c['status']=='PRODUCTIVE'
        assert c['constituent']['masks']==(3,) and c['constituent']['method']=='guarded-clause'
        assert accepts(F,(c['bit'],1-c['bit'])+(1,)*(n-2))
        if n<=16:stats['repair_checks']+=check_local(F,A,c)
        wide.append(dict(n=n,boundary=len(c['S']),old_work=a['used'],independent_work=b['used'],shared_work=c['used'],origin=c['constituent']['origin']))
        # The same local chart cannot transport the flip when it changes
        # the first coordinate's original syndrome. No fallback may erase A.
        bad=productive_polarity(F,n,0,(tuple(int(j==0) for j in range(n)),),1000000,width=4,constituents=shared)
        assert bad['status']=='UNKNOWN'
    # An arity-only observation is insufficient: both original parents
    # inhabited, but the selected productive bit must be different.
    H=((1,2),(-1,-2));F=H+((1,),);G=H+((-1,),)
    for formula,bit in ((F,1),(G,0)):
        p=productive_polarity(formula,2,0,(),200000,constituents=shared)
        assert p['status']=='PRODUCTIVE' and p['bit']==bit
    # y=x*z: for x=1 the repair must flip y iff z=1. No single
    # XOR mask serves both observed polarities on all local points.
    H=((-2,1),(-1,-3,2),(-1,3,-2))
    for bit in (0,1):
        for mask in (1,3):
            assert any(accepts(H,x) and x[0]!=bit and not accepts(H,tuple(v^int(j<2 and bool(mask>>j&1)) for j,v in enumerate(x))) for x in product((0,1),repeat=3))
    split=[];rep=ProductiveConstituents(symbolic_cap=200000,patch_cap=200000)
    for n in (8,16,32,64,128):
        F=H+tuple(c for j in range(4,n+1) for c in ((1,j),(-1,j)))
        p=productive_polarity(F,n,0,(),1000000,width=4,constituents=rep)
        assert p['status']=='PRODUCTIVE' and p['ratio']==(1,3)
        c=p['constituent'];assert c['method']=='guarded-clause' and c['split'] is not None and set(c['masks'])=={1,3}
        if n<=16:stats['repair_checks']+=check_local(F,(),p)
        split.append(dict(n=n,boundary=len(p['S']),work=p['used'],origin=c['origin'],split=c['split']))
    return dict(random=stats,wide=wide,split=split,bank=shared.stats)


def dense():
    # Exact original dense generator/digests from productive fibre campaign.
    seed=1342026
    def rnd(n):
        nonlocal seed
        seed=(1664525*seed+1013904223)&0xffffffff
        return (seed>>8)%n
    digests=[4169101407,1698613891,1533310347,3157614702,2045547640,1531585962];out=[]
    bank=ProductiveConstituents(symbolic_cap=4000,patch_cap=20000)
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
            a=productive_polarity(F,n,1,(),200000,constituents=ProductiveConstituents())
            b=productive_polarity(F,n,1,(),200000,constituents=bank)
            assert a['status']==b['status']=='UNKNOWN'
            out.append(dict(k=k,t=t,digest=h,old=a['used'],symbolic=b['used'],status=b['status']))
    return out

if __name__=='__main__':print(json.dumps(dict(campaign=campaign(),dense=dense()),sort_keys=True))
