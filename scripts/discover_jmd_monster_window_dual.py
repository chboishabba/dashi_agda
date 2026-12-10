"""Terminal price constraint generation: numerical proposals, exact separation.
Counters are logical events, not native time. Unknown is not a certificate."""
from pathlib import Path
import functools, time, json, hashlib, sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
class Refused(Exception): pass

def bits(g):
    while g:
        b=g&-g;yield b.bit_length()-1;g^=b

def discover(T,lo,limit=8_000_000,seconds=15,batch=512,rounds=30,seed=(),emit_cuts=False,prior=None,quiet=False,checkpoint=None):
    # `prior` is a mathematical premise of this API; CLI verifies it independently.
    # Seed cuts only constrain proposals; the complete separator controls admission.
    if not T or lo<1 or any(len(v)!=len(T[0]) or sum(v)<lo or any(not isinstance(x,int) or x<0 for x in v) for v in T):raise ValueError('terminal domain')
    if prior is not None and (len(prior)!=len(T) or any(not isinstance(x,int) or x<0 for x in prior)):raise ValueError('prior domain')
    n=len(T); B=[1<<i for i in range(n)]; allmask=(1<<n)-1; start=time.monotonic(); work=0
    stats=dict(pairs=0,meet_tests=0,split_iterations=0,reward_states=0,mask_checks=0,price_checks=0,lp_coefficients=0,lp_calls=0,eliminations=0,family_closed=0,nodes=0,greedy_merges=0,greedy_pair_tests=0,mst_tests=0,violated_subtrees=0,donor_family_closed=0,donor_checks=0)
    history=[]; cuts={}; D=1_000_000
    def charge(k,v=1):
        nonlocal work
        stats[k]+=v;work+=v
        if work>limit or ((work&4095)<v and time.monotonic()-start>seconds):raise Refused
    def meet(a,b):return tuple(map(min,zip(a,b)))
    def clip(v):return max(0,sum(v)-lo+1)
    pair=[[0]*n for _ in T]
    try:
        for i in range(n):
            for j in range(i):
                charge('pairs');x=clip(meet(T[i],T[j]));pair[i][j]=pair[j][i]=x
                if x:cuts[B[i]|B[j]]=x
    except Refused:return dict(status='UNKNOWN',lo=lo,work=work,stats=stats,history=history)
    try:
      for g,w in seed:
        if not 0<g<=allmask or w<0:raise ValueError("seed domain")
        charge('lp_coefficients',g.bit_count());cuts[g]=max(cuts.get(g,0),w)
    except Refused:return dict(status="UNKNOWN",lo=lo,work=work,stats=stats,history=history)
    compat=[sum(B[j] for j in range(n) if row[j]) for row in pair]
    @functools.lru_cache(None)
    def geom(g):
        i=(g&-g).bit_length()-1;h=g^B[i]
        if not h:return T[i]
        charge('meet_tests');return meet(T[i],geom(h))
    @functools.lru_cache(None)
    def reward(g):
        charge('reward_states')
        if g.bit_count()<2:return 0
        c=clip(geom(g));assert c>0
        if g.bit_count()==2:
            i,j=bits(g);return pair[i][j]
        best=greedy(g);upper=mst(g)
        if best==upper:return best
        a=(g-1)&g;b=g&-g
        while a:
            charge('split_iterations')
            if a&b:
                if c+mst(a)+mst(g^a)>best:best=max(best,c+reward(a)+reward(g^a))
                if best==upper:return best
            a=(a-1)&g
        return best
    @functools.lru_cache(None)
    def greedy(g):
        # Explicit feasible normalized hierarchy, not its maximum.
        Q=[T[i] for i in bits(g)];w=0
        while len(Q)>1:
            best=-1;win=None
            for i in range(len(Q)):
                for j in range(i):
                    charge('greedy_pair_tests');m=meet(Q[i],Q[j]);x=clip(m)
                    if x>best:best=x;win=(i,j,m)
            i,j,m=win;Q[i]=m;Q.pop(j);w+=best;charge('greedy_merges')
        return w
    @functools.lru_cache(None)
    def mst(g):
        ix=list(bits(g))
        if len(ix)<2:return 0
        todo={i:pair[ix[0]][i] for i in ix[1:]};w=0;lowest=10**9
        while todo:
            charge('mst_tests',len(todo));j=max(todo,key=todo.get);v=todo.pop(j);w+=v;lowest=min(lowest,v)
            for i in todo:charge('mst_tests');todo[i]=max(todo[i],pair[j][i])
        return w-lowest+clip(geom(g))
    def propose():
        rr=[];cc=[];cols=[]
        for j,(g,w) in enumerate(cuts.items()):
            ix=list(bits(g));charge('lp_coefficients',len(ix));rr.extend([j]*len(ix));cc.extend(ix);cols.append(w)
        A=csc_matrix((np.ones(len(rr)),(rr,cc)),shape=(len(cols),n))
        charge('lp_calls');remain=seconds-(time.monotonic()-start)
        if remain<=0:raise Refused
        res=linprog(np.ones(n),A_ub=-A,b_ub=-np.array(cols),bounds=(0,None),method='highs',options={'time_limit':max(.01,remain)})
        if not res.success:raise Refused
        p=[max(0,int(np.ceil(x*D-1e-5))) for x in res.x]
        for g,w in cuts.items():
            ix=list(bits(g));charge('price_checks',len(ix));z=D*w-sum(p[i] for i in ix)
            if z>0:p[ix[0]]+=z
        return p
    def separate(p):
        bad=[sum(B[j] for j in range(n) if D*pair[i][j]>p[i]) for i in range(n)]
        charge('mask_checks',n*n)
        # Prior is a separately verified adjacent-cutoff terminal dual at scale D.
        # For any nonempty group S: D F_lo(S) <= sum prior[S]+D(|S|-1).
        diff=[p[i]-prior[i]-D for i in range(n)] if prior is not None else None
        found={};order=sorted(range(n),key=lambda i:(p[i]-D*max(pair[i]),i));pos={i:j for j,i in enumerate(order)}
        def reduce(fixed,pool):
            change=True
            while change:
                change=False
                for i in bits(pool):
                    charge('mask_checks')
                    if not bad[i]&(fixed|pool):pool^=B[i];change=True;charge('eliminations')
            return pool
        def walk(fixed,pool,m,z):
            charge('nodes');pool=reduce(fixed,pool)
            if fixed:
                ix=list(bits(fixed));upper=0
                if diff is not None:
                    charge('donor_checks',len(ix)+pool.bit_count())
                    ds=D+sum(diff[i] for i in ix)
                    if ds+sum(min(0,diff[i]) for i in bits(pool))>=0:
                        charge('donor_family_closed');return True

                if len(ix)>1:
                    mx=[]
                    for i in ix:
                        charge('mask_checks',len(ix)-1);mx.append(max(pair[i][j] for j in ix if j!=i))
                    upper=sum(mx)-max(mx)
                if diff is not None:upper=min(upper,sum(prior[i] for i in ix)//D+len(ix)-1)
                if z<D*upper:upper=min(upper,mst(fixed))
                if z>=D*upper:slack=z-D*upper
                else:
                    w=greedy(fixed)
                    if z>=D*w:w=reward(fixed)
                    slack=z-D*w;charge('price_checks')
                    if slack<0:
                        if cuts.get(fixed,-1)>=w:raise AssertionError('existing cut violated')
                        found[fixed]=w;charge('violated_subtrees')
                        # A verified violation suffices to reject this proposal;
                        # descendants may be deferred to the next round.
                        return len(found)<batch
                loss=0
                for i in bits(pool):
                    vals=list(bits((fixed|pool)^B[i]));charge('mask_checks',len(vals))
                    loss+=min(0,p[i]-D*max((pair[i][j] for j in vals),default=0))
                    if slack+loss<0:break
                if slack+loss>=0:
                    charge('family_closed');return True
            for i in sorted(bits(pool),key=pos.__getitem__):
                pool^=B[i];charge('meet_tests');q=T[i] if m is None else meet(m,T[i])
                if not clip(q):continue
                nxt=0
                for j in bits(pool&compat[i]):
                    charge('meet_tests')
                    if clip(meet(q,T[j])):nxt|=B[j]
                if not walk(fixed|B[i],nxt,q,z+p[i]):return False
            return True
        complete=walk(0,allmask,None,0)
        return complete and not found,found
    try:
        for r in range(rounds):
            p=propose();before=work;complete,found=separate(p)
            item=dict(round=r+1,columns=len(cuts),proposal_price=sum(p),violations=len(found),complete_scan=complete,separation_work=work-before,work=work)
            history.append(item)
            if not quiet:print(json.dumps(dict(lo=lo,**item)),flush=True)
            if complete and not found:
                return dict(status='VERIFIED',lo=lo,scale=D,prices=p,lower=sum(map(clip,T))-sum(p)//D,stats=stats,history=history,work=work,**({"cuts":[[str(g),w] for g,w in cuts.items()]} if emit_cuts else {}))
            for g,w in found.items():cuts[g]=max(cuts.get(g,0),w)
            if checkpoint is not None:checkpoint(dict(status='UNKNOWN',lo=lo,work=work,stats=stats,history=history,cuts=[[str(g),w] for g,w in cuts.items()]))
    except Refused:pass
    return dict(status='UNKNOWN',lo=lo,work=work,stats=stats,history=history,columns=len(cuts),cached_rewards=reward.cache_info().currsize,**({"cuts":[[str(g),w] for g,w in cuts.items()]} if emit_cuts else {}))

def main():
    P=Path(__file__).parent;F=P/"fixtures"/"jmd_monster_prime_exponents.txt"
    if not F.exists():F=P/"jmd_monster_prime_exponents.txt"
    b=F.read_bytes()
    if hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()!="d20fe421f66f2d6feea606619971d73181ba35c0":raise ValueError("fixture hash")
    s=b.decode().strip();U=list(dict.fromkeys(tuple(int(s[i+j:i+j+2]) for j in range(0,30,2)) for i in range(0,len(s),30)));lo=int(sys.argv[1]);ids=[i for i,v in enumerate(U) if sum(v)>=lo];seed=[]
    prior=None
    if len(sys.argv)>4:
        donor=json.loads(Path(sys.argv[4]).read_text());idx={i:j for j,i in enumerate(ids)};shift=donor['lo']-lo
        if shift<0:raise ValueError('donor cutoff')
        if len(sys.argv)>5 and sys.argv[5]=='--prior':
            if donor['status']!='VERIFIED' or donor['scale']!=1_000_000 or shift!=1:raise ValueError('prior domain')
            from check_jmd_monster_implicit_dual import verify_dual
            if donor['ids']!=[i for i,v in enumerate(U) if sum(v)>=donor['lo']]:raise ValueError('donor scope')
            prior_receipt=verify_dual([U[i] for i in donor['ids']],donor['lo'],donor['scale'],donor['prices'])
            print(json.dumps({'separately_charged_donor_reverification':prior_receipt}),flush=True)
            prior=[0]*len(ids)
            for i,v in zip(donor['ids'],donor['prices']):prior[idx[i]]=v
        for g,w in donor['cuts']:
            g=int(g);h=sum(1<<idx[donor['ids'][i]] for i in bits(g));seed.append((h,w+shift*(g.bit_count()-1)))
    out=Path.cwd()/f'discovery{lo}.json'
    def save(q):
        q['ids']=ids
        tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(q)+'\n');tmp.replace(out)
    q=discover([U[i] for i in ids],lo,int(sys.argv[2]),float(sys.argv[3]),seed=seed,emit_cuts=True,prior=prior,checkpoint=save)
    save(q);print(json.dumps({k:v for k,v in q.items() if k!='cuts'}),flush=True)
def controls():
    from check_jmd_monster_implicit_dual import verify_dual
    V=[tuple((i>>j)&1 for j in range(3)) for i in range(1,8)]
    cases=full_checks=0
    for m in range(1,128):
        for lo in range(1,4):
            T=[v for i,v in enumerate(V) if m>>i&1 and sum(v)>=lo]
            if not T:continue
            q=discover(T,lo,200000,3,quiet=True)
            if q['status']!='VERIFIED':raise AssertionError((T,lo,q))
            verify_dual(T,lo,q['scale'],q['prices']);cases+=1
            # Independently enumerate every admissible group and every split.
            F={0:0};n=len(T)
            for g in sorted(range(1,1<<n),key=int.bit_count):
                ix=list(bits(g));c=sum(min(T[i][j] for i in ix) for j in range(len(T[0])))-lo+1
                if c<=0:continue
                if len(ix)==1:w=0
                else:
                    a=(g-1)&g;best=0
                    while a:
                        best=max(best,F[a]+F[g^a]);a=(a-1)&g
                    w=c+best
                F[g]=w;full_checks+=1
                if sum(q['prices'][i] for i in ix)<q['scale']*w:raise AssertionError('full dual oracle')
    q=discover([(1,1),(1,0)],1,0,1,quiet=True)
    if q['status']!='UNKNOWN' or 'prices' in q:raise AssertionError('budget refusal')
    print(json.dumps({'controls':cases,'full_group_inequalities':full_checks,'zero_budget_refusal':True}))
if __name__=='__main__':
    if sys.argv[1]=='--controls':controls()
    else:main()
