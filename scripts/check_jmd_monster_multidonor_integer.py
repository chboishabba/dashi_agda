"""Integer-valued donor transport, coarse family verification and paid proposal.

Reuses the actual signed donor support constructor; no duplicate codec or
geometry owner. The donor bound is a sufficient upper reward, not necessarily
the actual optimal hierarchy reward. Caps refuse; no uniform polynomial claim.
"""
import json, random, sys, time
from itertools import product
from check_jmd_monster_signed_donor import (
    D, P, FIXTURE, TIGHT, DISCOVERY, require, pinned, supports, verify
)

PREVIOUS='a47098c5823d0d92ff3f5e7f021c39eb265ada41'
RECEIPT='51692cbe45a3b13dcf9002420b890b80f5086ba4'

def active(U,r):
    return [i for i,v in enumerate(U) if sum(v)>=r]

def minimal(U,r):
    ids=active(U,r)
    return [i for i in ids if not any(j!=i and all(x<=y for x,y in zip(U[j],U[i])) for j in ids)]

def domain(U,r,donors):
    ids=active(U,r)
    old=set(active(U,r+1))
    require(bool(donors) and all(set(p)==old and all(isinstance(x,int) and x>=0 for x in p.values()) for p in donors),'donor scope')
    T=[U[i] for i in ids]
    M,st=supports(T,r)
    a=[[p.get(i,0) for i in ids] for p in donors]
    return ids,T,M,st,a

def separate(M,a,p,cap=5_000_000):
    """All binary subsets of each complete support family are covered or a
    real violating sufficient inequality is returned. Not a proof that
    a violating inequality witnesses an actual hierarchy dual violation.
    """
    n=len(p);k=len(a)
    require(k>0 and all(len(v)==n and all(isinstance(x,int) and x>=0 for x in v) for v in a),'donor domain')
    require(all(isinstance(x,int) and x>=0 for x in p),'price domain')
    stats=dict(nodes=0,closed=0,subsets_skipped=0,leaf=0,donor_tests=0,sort_terms=0,full=0,positive_suffix_terms=0)
    found={}
    for m in M:
        require(len(set(m))==len(m) and all(0<=i<n for i in m),'support domain')
        stats['full']+=1<<len(m)
        order=sorted(m,key=lambda i:(-max(abs(D+v[i]-p[i]) for v in a),i))
        stats['sort_terms']+=len(m)*k
        A=[tuple(v[i] for v in a) for i in order]
        R=[p[i]-D for i in order];l=len(m)
        pos=[(0,)*k]*(l+1);roundpos=[(0,)*k]*(l+1)
        for j in range(l-1,-1,-1):
            pos[j]=tuple(x+max(0,y-R[j]) for x,y in zip(pos[j+1],A[j]))
            roundpos[j]=tuple(x+max(0,D*((y+D-1)//D)-R[j]) for x,y in zip(roundpos[j+1],A[j]))
            stats['positive_suffix_terms']+=2*k
        def dfs(j,acc,r,mask):
            stats['nodes']+=1
            if stats['nodes']>cap:raise RuntimeError('family node refusal')
            for i in range(k):
                stats['donor_tests']+=1
                if acc[i]-r+pos[j][i]<=D or D*(acc[i]//D)-r+roundpos[j][i]<=D:
                    stats['closed']+=1
                    stats['subsets_skipped']+=1<<(l-j)
                    return None
            if j==l:
                stats['leaf']+=1
                card=mask.bit_count();w=min(acc)//D+card-1
                if card>1 and D*w>r+card*D:
                    return tuple(sorted(order[t] for t in range(l) if mask>>t&1)),w
                return None
            v=dfs(j+1,tuple(x+y for x,y in zip(acc,A[j])),r+R[j],mask|(1<<j))
            return v if v else dfs(j+1,acc,r,mask)
        q=dfs(0,(0,)*k,0,0)
        if q:found[q[0]]=q[1]
    if not found:require(stats['subsets_skipped']+stats['leaf']==stats['full'],'family coverage')
    return found,stats

def verify_record(U,r,donors,record):
    ids,T,M,st,a=domain(U,r,donors);p=record['prices']
    require(record['ids']==ids and len(p)==len(ids),'record scope')
    found,stats=separate(M,a,p)
    require(not found,'unverified candidate')
    lower=sum(sum(v)-r+1 for v in T)-sum(p)//D
    require(sum(p)==record['price_total'] and lower==record['lower'],'record expenditure')
    if 'final_screen' in record:
        require(all(stats[k]==record['final_screen'][k] for k in record['final_screen']) and stats['full']==record['verification_subsets'],'screen receipt')
    return dict(zip(ids,p)),dict(lo=r,lower=lower,support=st,screen=stats)

def verify_ordinary(U,r,q):
    ids=minimal(U,r);w=q['weights'];T=[U[i] for i in ids]
    require(ids==q['ids'] and len(w)==len(ids) and all(isinstance(x,int) and x>=0 for x in w),'ordinary scope')
    M,st=supports(T,r)
    cap=max(sum(w[i] for i in m) for m in M)
    lower=(sum(w)+D-1)//D
    require(cap<=D and sum(w)==q['total'] and lower==q['lower'],'ordinary certificate')
    return dict(lo=r,lower=lower,cap=cap,support=st)

def subset_sums(x):
    import numpy as np
    s=np.zeros(1,dtype=np.int64)
    for v in x:s=np.concatenate((s,s+v))
    return s

def dense_bounds(M,a,cap=20_000_000):
    import numpy as np
    require(sum(1<<len(m) for m in M)<=cap,'dense subset refusal')
    require(all(sum(v)<2**55 for v in a),'int64 donor domain')
    a=np.array(a,dtype=np.int64);out=[]
    for m in M:
        k=len(m)
        b=np.minimum.reduce([subset_sums(v[m]) for v in a])//D+subset_sums(np.ones(k,dtype=np.int64))-1
        b[0]=0;b[1<<np.arange(k)]=0;out.append(b)
    return out

def propose(U,r,donors,method='screen',rounds=40,mode=0,target=None):
    """Bounded LP candidate producer. All arithmetic admission is independent.
    Method dense was used for ranks20/19; screen for 18/17. Timings and
    counters do not bound numerical LP internals or native allocation.
    """
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    require(0<rounds<=40 and method in ('screen','dense'),'proposal policy')
    ids,T,M,st,a=domain(U,r,donors);n=len(ids);start=time.monotonic()
    cuts={};history=[];coef=visits=repairs=0;tot={}
    def add(m):
        if len(m)>1:cuts[tuple(m)]=min(sum(v[i] for i in m) for v in a)//D+len(m)-1
    for m in M:
        add(m)
        for j in range(len(m)):
            for i in range(j):add((m[i],m[j]))
    B=dense_bounds(M,a) if method=='dense' else None
    def scan(p):
        nonlocal visits
        if B is None:
            bad,s=separate(M,a,p)
            for k,v in s.items():tot[k]=tot.get(k,0)+v
            return bad
        require(sum(p)<2**55,'int64 price domain')
        pp=np.array(p,dtype=np.int64);bad={}
        for m,b in zip(M,B):
            v=b*D-subset_sums(pp[m]);x=int(np.argmax(v));visits+=len(v)
            if v[x]>0:bad[tuple(i for j,i in enumerate(m) if x>>j&1)]=int(b[x])
        return bad
    def refusal():
        return dict(status='UNKNOWN',lo=r,history=history,lp_coefficients=coef,subset_visits=visits,separation=tot,repairs=repairs)
    try:
        for k in range(rounds):
            rr=[];cc=[];rhs=[]
            for j,(m,w) in enumerate(cuts.items()):
                rr.extend([j]*len(m));cc.extend(m);rhs.append(-w)
            vv=[-1.]*len(rr)
            if target is not None:
                rr.extend([len(rhs)]*n);cc.extend(range(n));vv.extend([1.]*n);rhs.append(target)
            coef+=len(vv)
            mat=csr_matrix((vv,(rr,cc)),shape=(len(rhs),n))
            obj=np.ones(n) if mode==0 else np.array([1+0.15*((i*7919+369)%101)/101 for i in range(n)])
            sol=linprog(obj,A_ub=mat,b_ub=np.array(rhs),bounds=(0,None),method='highs',options={'time_limit':10})
            if not sol.success:return refusal()
            p=[max(0,int(np.ceil(x*D-1e-5))) for x in sol.x]
            for m,w in cuts.items():
                z=w*D-sum(p[i] for i in m)
                if z>0:p[m[0]]+=z
            bad=scan(p)
            history.append([k+1,len(cuts),sum(p),len(bad)])
            if not bad:break
            cuts.update(bad)
        for _ in range(20):
            if not bad:break
            for m,w in bad.items():
                z=w*D-sum(p[i] for i in m)
                if z>0:p[m[0]]+=z;repairs+=1
            bad=scan(p)
        if bad:
            for delta in [1,10,100,1000,10000,100000]:
                trial=[v+delta for v in p]
                bad=scan(trial)
                if not bad:p=trial;break
        if bad:return refusal()
        bad,final=separate(M,a,p)
        require(not bad,'independent final screen')
        return dict(status='VERIFIED',lo=r,ids=ids,prices=p,price_total=sum(p),lower=sum(sum(v)-r+1 for v in T)-sum(p)//D,history=history,lp_coefficients=coef,subset_visits=visits,separation=tot,repairs=repairs,final=final,elapsed=time.monotonic()-start)
    except RuntimeError:return refusal()

def propose_ordinary(U,r):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    ids=minimal(U,r);M,_=supports([U[i] for i in ids],r);rr=[];cc=[]
    for j,m in enumerate(M):rr.extend([j]*len(m));cc.extend(m)
    sol=linprog(-np.ones(len(ids)),A_ub=csr_matrix((np.ones(len(rr)),(rr,cc)),shape=(len(M),len(ids))),b_ub=np.ones(len(M)),bounds=(0,1),method='highs',options={'time_limit':10})
    if not sol.success:return dict(status='UNKNOWN',lo=r)
    w=[int(max(0,x)*D) for x in sol.x]
    cap=max(sum(w[i] for i in m) for m in M)
    if cap>D:w=[x*D//cap for x in w]
    q=dict(status='VERIFIED',lo=r,ids=ids,weights=w,total=sum(w),lower=(sum(w)+D-1)//D,lp_coefficients=len(rr))
    verify_ordinary(U,r,q)
    return q

def controls():
    rng=random.Random(369);cases=checks=valid=0
    for n in range(1,10):
        for k in range(1,5):
            for _ in range(50):
                a=[[rng.randrange(0,5000001) for i in range(n)] for j in range(k)]
                p=[rng.randrange(0,5000001) for i in range(n)]
                bad=False
                for x in product(range(2),repeat=n):
                    ix=[i for i in range(n) if x[i]]
                    w=min(sum(v[i] for i in ix) for v in a)//D+len(ix)-1
                    bad=bad or (len(ix)>1 and D*w>sum(p[i] for i in ix));checks+=1
                found,stats=separate([list(range(n))],a,p)
                require(bool(found)==bad,'subset oracle')
                for m,w in found.items():
                    require(w==min(sum(v[i] for i in m) for v in a)//D+len(m)-1 and D*w>sum(p[i] for i in m),'violating subset')
                cases+=1;valid+=not bad
    V=list(product(range(2),repeat=3));covercases=0
    for mask in range(1,256):
        U=[v for i,v in enumerate(V) if mask>>i&1]
        for r in range(1,4):
            ids=active(U,r)
            if not ids:continue
            small=minimal(U,r);pts=[v for v in V if sum(v)==r]
            for z in range(1<<len(pts)):
                def covers(js):return all(any(z>>i&1 and all(x<=y for x,y in zip(w,U[j])) for i,w in enumerate(pts)) for j in js)
                require(covers(ids)==covers(small),'minimal demand oracle');covercases+=1
    require((cases,checks,valid,covercases)==(1800,204400,462,4208),'controls regression')
    return dict(screen_cases=cases,subset_comparisons=checks,valid=valid,minimal_cover_comparisons=covercases)

def main():
    s=pinned('jmd_monster_prime_exponents.txt',FIXTURE).decode().strip()
    rows=[tuple(int(s[i+j:i+j+2]) for j in range(0,30,2)) for i in range(0,len(s),30)]
    U=list(dict.fromkeys(rows));require((len(rows),len(U))==(194,170),'fixture')
    a=json.loads(pinned('jmd_monster_window_dual_tight.json',TIGHT))['21'][0]
    b=json.loads(pinned('jmd_monster_price_discovery_receipt.json',DISCOVERY))['certificates']['21']
    ids,scale,pa,cliques,_=a
    require(not cliques and ids==active(U,21)==b['ids'] and D%scale==0 and b['scale']==D,'initial donors')
    require(len(pa)==len(ids)==len(b['prices']),'initial dimensions')
    A=dict(zip(ids,[x*(D//scale) for x in pa]));B=dict(zip(ids,b['prices']))
    if '--verify-donors' in sys.argv:
        from check_jmd_monster_implicit_dual import verify_dual
        for donor in (A,B):print(json.dumps({'separately_charged_donor':verify_dual([U[i] for i in ids],21,D,[donor[i] for i in ids])}),flush=True)
    old=json.loads(pinned('jmd_monster_signed_donor_receipt.json',PREVIOUS))
    require(old['fixture']==FIXTURE and old['donors']=={'tight':TIGHT,'discovery':DISCOVERY} and old['scale']==D,'prior receipt')
    prior=[]
    for q in old['records'][:2]:
        v,_=verify(U,20,A,B,q['rebate'],q);prior.append(v)
    q=json.loads(pinned('jmd_monster_multidonor_integer_receipt.json',RECEIPT))
    require(q['fixture']==FIXTURE and q['previous_receipt']==PREVIOUS and q['scale']==D,'new receipt')
    require([(x['id'],x['lo']) for x in q['records']]==[('20',20),('19a',19),('19b',19),('18',18)],'record order')
    saved={}
    for rec in q['records']:
        r=rec['lo'];donors=[A,B] if r==20 else prior+[saved['20']] if r==19 else [saved['19a'],saved['19b']]
        saved[rec['id']],z=verify_record(U,r,donors,rec);print(json.dumps(z),flush=True)
    ordinary={}
    require([z['lo'] for z in q['ordinary']]==list(range(4,19)),'ordinary order')
    for z in q['ordinary']:
        ordinary[z['lo']]=verify_ordinary(U,z['lo'],z)['lower']
    require(sum(ordinary.values())==252 and 13+sum(v for r,v in ordinary.items() if r<18)+q['records'][-1]['lower']==q['global_lower']==1071,'disjoint accounting')
    print(json.dumps({'controls':controls(),'ordinary':ordinary,'lower':1071,'upper':1169}),flush=True)
    if '--discover' in sys.argv:
        # Separate reproducible policy arms, not an uncharged best-of race.
        for rec in q['records']:
            r=rec['lo'];donors=[A,B] if r==20 else prior+[saved['20']] if r==19 else [saved['19a'],saved['19b']]
            z=propose(U,r,donors,method='screen' if r==18 else 'dense',mode=int(rec['id']=='19b'),target=808 if rec['id']=='19b' else None)
            print(json.dumps(z),flush=True)
    if '--ordinary' in sys.argv:
        for r in range(4,19):print(json.dumps(propose_ordinary(U,r)),flush=True)

if __name__=='__main__':main()
