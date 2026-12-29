"""Original productive polarity, prefix compaction and dense endpoint campaign."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from collections import Counter
from check_pnp_conditional_autarky import project,productive_polarity,accepts
from check_pnp_binary_support_endpoint import direct,ContinuationAllowance
from check_pnp_unified_endpoint import solve
from check_pnp_local_autarky import descend
import json,sys
OPT=dict(component_width=None,boundary_width=None,syndrome_budget=0,normal_budget=0,dual_budget=0,phase_budget=0,mobius_budget=0,prefix_budget=0,patch_budget=0,trellis_budget=0)
def witnesses(F,n,A,t):
    return [x for x in product((0,1),repeat=n) if accepts(F,x) and all(sum(a*b for a,b in zip(r,x))%3==v for r,v in zip(A,t))]
def polarity_campaign():
    rng=Random(369181);C=Counter()
    for case in range(1000):
        n=rng.randrange(1,9)
        F=tuple(tuple((j+1)*rng.choice((-1,1)) for j in rng.sample(range(n),rng.randrange(min(n,4)+1))) for _ in range(rng.randrange(10)))
        if case%5==0:F=tuple((i+1,(i+1)%n+1) for i in range(n))
        A=tuple(tuple(rng.randrange(3) for _ in range(n)) for _ in range(case%3));t=tuple(rng.randrange(3) for _ in A)
        S=witnesses(F,n,A,t);C['cases']+=1;C['assignments']+=1<<n;C['inhabited']+=bool(S)
        i=rng.randrange(n)
        for cap in (0,32,200000):
            p=productive_polarity(F,n,i,A,cap);C['producer_calls']+=1;C['producer_'+p['status']]+=1;assert p['used']<=cap
            if p['status']=='PRODUCTIVE':
                d=p['bit'];rho=Q(*p['ratio']);assert 0<rho<=1 and sum(x[i]==d for x in S)>=rho*len(S)
                D=p['D'];P,used=project(F,n,D,10**7,4,A,observe=i);assert P is not None
                S0=P['S'];H=[c for c in F if any(abs(l)-1 in D for l in c)];hist={}
                for bits in product((0,1),repeat=len(D)+len(S0)):
                    z=dict(zip(D+S0,bits))
                    if not accepts(H,z):continue
                    k=(tuple(z[j] for j in S0),tuple(sum(r[j]*z[j] for j in D)%3 for r in A))
                    hist.setdefault(k,[0,0])[z[i]]+=1
                assert P['hist']==hist and Q(*p['ratio'])==min(Q(h[d],sum(h)) for h in hist.values());C['local_hist_checks']+=len(hist)
            elif p['status']=='EMPTY':assert not S
        for split in (0,1,4):
            out=[]
            for name,budget in [('baseline',0),('polarity',20000)]:
                B=ContinuationAllowance(200000);s,x,R=direct(F,n,B,A,t,split_budget=split,cell_options=OPT,joint=True,polarity_budget=budget)
                assert B.left>=0 and B.left+sum(B.charges.values())==B.total
                assert s!='EMPTY' or not S;assert s!='WITNESS' or x in S
                json.dumps(R);W=S
                for r in R:
                    j=r['i'];c=(sum(x[j]==0 for x in W),sum(x[j]==1 for x in W));m=sum(c)
                    assert r['parent'][0]<=m<=r['parent'][1] and all(l<=v<=u for l,v,u in zip(r['lo'],c,r['hi']))
                    p=r.get('polarity')
                    if p and p['status']=='PRODUCTIVE':
                        C['productive_steps']+=1;assert c[p['bit']]>=Q(*p['ratio'])*m
                    d=r['chosen']
                    if d is not None:
                        if m:assert c[d]>0 and abs(Q(*r['normalized_hat'])-Q(c[0]-c[1],m))<1;C['strict']+=bool(m)
                        W=[x for x in W if x[j]==d]
                    C['receipts']+=1
                C[name+'_'+str(split)+'_'+s]+=1;C['receiver_runs']+=1;out.append(s)
            if out==['UNKNOWN','WITNESS']:C['extra_witness']+=1
    assert productive_polarity((),2,0,((1,1),),10000)['status']=='UNKNOWN'
    # Actual inspected visual, with non-pure target and retained F3 sum.
    F=((-1,-3,-2),(3,-4,2),(5,3,1),(-2,4),(-5,-3,1));A=((1,1,2,1,2),)
    q=productive_polarity(F,5,0,A,1000000)
    assert q['bit']==1 and q['ratio']==(1,3) and q['D']==(0,1,2,4) and q['S']==(3,) and q['keys']==6
    assert len(witnesses(F,5,A,(1,)))==4
    return dict(C)

def handoff_campaign():
    rng=Random(369183);C=Counter();scales=[]
    kw=dict(joint=True,split_budget=0,cell_options=OPT)
    for j in range(600):
        n=rng.randrange(2,9);F=tuple(tuple((i+1)*rng.choice((-1,1)) for i in rng.sample(range(n),rng.randrange(min(n,4)+1))) for _ in range(rng.randrange(9)))
        if j%2==0:F=((1 if j%4==0 else -1,),)+F
        S=witnesses(F,n,(),());C['sources']+=1;C['assignments']+=1<<n
        st,x,R=direct(F,n,ContinuationAllowance(100000),**kw)
        if st!='UNKNOWN':continue
        prefix=tuple(r['chosen'] for r in R if r['chosen'] is not None)
        if not prefix:continue
        k=len(prefix);G=tuple(tuple((abs(l)-k)*(1 if l>0 else -1) for l in c if abs(l)>k) for c in F if not any(abs(l)<=k and prefix[abs(l)-1]==int(l>0) for l in c))
        W=[prefix+x for x in product((0,1),repeat=n-k) if accepts(G,x)];assert set(W)=={x for x in S if x[:k]==prefix};assert bool(W)==bool(S);C['prefixes']+=1;C['suffix_assignments']+=1<<(n-k)
        if any(descend(H,m,1000000)[0]=='UNKNOWN' for H,m in ((F,n),(G,n-k))):continue
        for mode in (False,True):
            s,x,rec=solve(F,n,8000000,conditional=False,resume_binary=mode,direct_options=kw)
            assert s==('WITNESS' if S else 'EMPTY') and (x in S if S else x is None)
            assert rec['left']+sum(a['allocated'] for a in rec['attempts'])==rec['total']
            if mode:assert rec['attempts'][0]['prefix']==prefix and rec['attempts'][0]['residual_n']==n-k
            C['dispatcher_runs']+=1
    for k in (4,16,64,128):
        n=k+8;F=tuple((i+1 if i%2==0 else -i-1,) for i in range(k))+tuple((i+1,i+2) for i in range(k,n,2));z=[]
        for mode in (False,True):
            s,x,R=solve(F,n,100000000,conditional=False,resume_binary=mode,direct_options=kw)
            assert s=='WITNESS' and accepts(F,x);a,b=R['attempts'];assert b['route']=='local-autarky';z.append(dict(mode=mode,local=b['used'],handoff=a.get('handoff',0),residual_n=a.get('residual_n',n)))
        scales.append((k,z))
    s,x,R=solve(((1,),(2,3)),3,100000,shares=(0,100000,0),conditional=False,resume_binary=True,direct_options=kw)
    assert s=='WITNESS' and R['attempts'][0]['handoff_refused'];C['handoff_refusal']+=1
    try:solve(((1,),),1,10000,direct_options=dict(rows=((1,),),target=(0,)))
    except ValueError:C['affine_refusal']+=1
    else:raise AssertionError('affine dropped')
    return dict(counts=dict(C),scales=scales)

def dense_campaign():
    seed=1342026
    def rnd(n):
        nonlocal seed
        seed=(1664525*seed+1013904223)&0xffffffff
        return (seed>>8)%n
    digests=[4169101407,1698613891,1533310347,3157614702,2045547640,1531585962];out=[]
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
            s,x,R=direct(F,len(T)+1,ContinuationAllowance(200000),split_budget=0,cell_options=OPT,joint=True,polarity_budget=200000)
            assert s=='UNKNOWN' and R[0]['chosen']==1 and R[1]['polarity']['status']=='UNKNOWN'
            row=dict(k=k,t=t,digest=h,local_producer=R[1]['polarity'])
            if '--node' in sys.argv:
                # Complete real Python -> Node path; not a mock transport.
                s,x,r=solve(F,len(T)+1,82000000,shares=(2000000,80000000,0),local=False,legacy=False,resume_binary=True,owner_budget=80000000,owner_delayed_root=True,direct_options=dict(joint=True,split_budget=0,cell_options=OPT,polarity_budget=200000))
                assert s=='WITNESS' and accepts(F,x) and r['attempts'][0]['prefix']==(1,)
                row['owner']=r['attempts'][1]
            out.append(row)
    return out

if __name__=='__main__':print(json.dumps(dict(polarity=polarity_campaign(),handoff=handoff_campaign(),dense=dense_campaign()),sort_keys=True))
