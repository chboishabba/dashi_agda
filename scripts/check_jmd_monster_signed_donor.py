"""Signed adjacent-cutoff donor verification and optional price proposal.

This is a restricted consumer of the existing clipped hierarchy, complete
support quotient and verified donor terminal-price owners. No new codec.
No general polynomial acquisition, native-clock or SAT claim.
"""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import hashlib,json,random,sys

D=1000000
P=Path(__file__).parent/'fixtures'
FIXTURE='d20fe421f66f2d6feea606619971d73181ba35c0'
TIGHT='839fd2ff6d57e04c1db00c5384102b877dfa61bf'
DISCOVERY='b220581e42cc2ae966f8ecb46629c45ea6e7f472'

def require(ok,msg):
    if not ok:raise ValueError(msg)

def pinned(name,sha):
    b=(P/name).read_bytes()
    require(hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()==sha,'pinned source '+name)
    return b

def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m^=b

def supports(T,r,cap=180000):
    """Complete maximal supports on ALL active terminals, including rank r.
    Equal support prefix with higher accumulated rank dominates for this
    admission consumer only. An overshooting prefix can be trimmed to r.
    """
    n=len(T);d=len(T[0]);full=(1<<n)-1
    thresholds=[[sum(1<<i for i,v in enumerate(T) if v[j]>=k)
                 for k in range(min(r,max(v[j] for v in T))+1)] for j in range(d)]
    order=sorted(range(d),key=lambda j:-len(thresholds[j]))
    states={full:0};out=set();checks=0;peak=1
    for pos,j in enumerate(order):
        suffix=[sum(v[k] for k in order[pos+1:]) for v in T]
        viable=[sum(1<<i for i,x in enumerate(suffix) if x>=k) for k in range(r+1)]
        nxt={}
        for s,z in states.items():
            for k,m in enumerate(thresholds[j]):
                checks+=1;t=s&m
                if not t:break
                v=z+k
                if v>=r:out.add(t);continue
                t&=viable[r-v]
                if t and nxt.get(t,-1)<v:nxt[t]=v
        states=nxt;peak=max(peak,len(states))
        require(len(states)+len(out)<=cap,'support budget refusal')
    inv=[[] for _ in T];maxs=[];dominance=0
    for m in sorted(out,key=lambda x:(-x.bit_count(),x)):
        ix=list(bits(m));j=min(ix,key=lambda i:len(inv[i]));dom=False
        for q in inv[j]:
            dominance+=1
            if q&m==m:dom=True;break
        if not dom:
            maxs.append(ix)
            for i in ix:inv[i].append(m)
    return maxs,dict(checks=checks,peak=peak,raw=len(out),maximal=len(maxs),dominance=dominance)

def envelope(M,q,d):
    """Independent rational family screen: one lambda certifies all subsets."""
    cand={Q(-1),Q(1),Q(0)}|{Q(q[i],d[i]) for i in M if d[i] and abs(q[i])<=abs(d[i])}
    return min(sum(max(0,q[i]-t*d[i]) for i in M) for t in cand)

def worst(M,q,d):
    """Fractional orientation separator for proposals, via signed knapsack.
    Start with all coordinates, remove same-sign contributions in increasing
    lost rebate / removed imbalance ratio, stop at zero or unit marginal.
    """
    x={i:1 for i in M};t=sum(d[i] for i in M);v=sum(q[i] for i in M)
    if t:
        sign=1 if t>0 else -1;t=abs(t)
        ix=[i for i in M if sign*d[i]>0 and q[i]<sign*d[i]]
        ix.sort(key=lambda i:Q(q[i],abs(d[i])) if isinstance(q[i],int) else q[i]/abs(d[i]))
        for i in ix:
            a=abs(d[i]);y=min(1,Q(t,a)) if isinstance(t,int) else min(1,t/a)
            x[i]=1-y;v-=q[i]*y;t-=a*y
            if not t:break
    return v-t,x

def scope(U,lo,A,B):
    ids=[i for i,v in enumerate(U) if sum(v)>=lo];T=[U[i] for i in ids]
    require(set(A)==set(B)=={i for i,v in enumerate(U) if sum(v)>=lo+1},'adjacent donor scope')
    require(all(isinstance(x,int) and x>=0 for p in (A,B) for x in p.values()),'donor prices')
    require(all((A.get(i,0)+B.get(i,0))%2==0 for i in ids),'midpoint scale parity')
    p=[(A.get(i,0)+B.get(i,0))//2 for i in ids]
    d=[(A.get(i,0)-B.get(i,0))//2 for i in ids]
    return ids,T,p,d

def verify(U,lo,A,B,q,expected=None):
    """Donor validity is a premise; main pins or independently verifies it."""
    ids,T,p,d=scope(U,lo,A,B)
    require(len(q)==len(ids) and all(isinstance(x,int) and 0<=x<=p[i]+D for i,x in enumerate(q)),'rebate domain')
    M,stats=supports(T,lo);mx=max(envelope(m,q,d) for m in M)
    require(mx<=D,'invalid signed envelope')
    prices=[p[i]+D-x for i,x in enumerate(q)]
    lower=sum(sum(v)-lo+1 for v in T)-sum(prices)//D
    if expected is not None:
        require(expected['price_total']==sum(prices) and expected['lower']==lower,'receipt mismatch')
    return dict(zip(ids,prices)),dict(lo=lo,lower=lower,price_total=sum(prices),maximum=str(mx),stats=stats)

def acquire(U,lo,A,B,mode='sum',target=None,rounds=40):
    """Numerical candidate generator. Exact verifier, not LP status, admits.
    The round cap does not bound LP internals or bit costs; do not equate
    logical counters with a native clock.
    """
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    require(0<rounds<=40,'round cap')
    ids,T,p,d=scope(U,lo,A,B);M,st=supports(T,lo);n=len(T)
    cuts={};hist=[];coeff=visits=coords=0
    def add(x,rhs):
        k=tuple((i,float(v)) for i,v in x.items() if v);cuts[k]=min(cuts.get(k,float('inf')),rhs)
    for m in M:add(dict.fromkeys(m,1),1+abs(sum(d[i] for i in m))/D)
    for k in range(rounds):
        rr=[];cc=[];vv=[];rhs=[]
        for j,(key,b) in enumerate(cuts.items()):
            for i,v in key:rr.append(j);cc.append(i);vv.append(v)
            rhs.append(b)
        if target is not None:
            j=len(rhs);rr.extend([j]*n);cc.extend(range(n));vv.extend([-1]*n);rhs.append(-target)
        coeff+=len(vv)
        mat=csr_matrix((vv,(rr,cc)),shape=(len(rhs),n))
        obj=-np.ones(n) if mode=='sum' else -np.array([((i*7919+369)%101+1)/101 for i in range(n)])
        res=linprog(obj,A_ub=mat,b_ub=rhs,bounds=[(0,1+x/D) for x in p],method='highs',options={'time_limit':15})
        require(res.success,'LP refusal')
        q=res.x;bad=0;mx=0;ds=[v/D for v in d]
        for m in M:
            visits+=1;coords+=len(m);val,x=worst(m,q,ds);mx=max(mx,val)
            if val>1+1e-8:bad+=1;add(x,1+abs(sum(d[i]*v for i,v in x.items()))/D)
        hist.append([k+1,len(cuts),float(sum(q)),bad,float(mx)])
        if not bad:break
    # Even rebates preserve an even price midpoint for the rank-20 donors.
    # Conservative shrink works even after numerical stall; no optimality claim.
    q=[2*int(max(0,x)*D/2) for x in q]
    mx=max(worst(m,q,d)[0] for m in M)
    if mx>D:q=[2*int(Q(x*D,2*mx)) for x in q]
    prices,result=verify(U,lo,A,B,q)
    return prices,dict(**result,rebate=q,history=hist,lp_coefficients=coeff,family_visits=visits,family_coords=coords)

def controls():
    V=list(product(range(2),repeat=3));cases=points=0
    for mask in range(1,1<<len(V)):
        for lo in range(1,4):
            T=[v for i,v in enumerate(V) if mask>>i&1 and sum(v)>=lo]
            if not T:continue
            ms,_=supports(T,lo);actual={sum(1<<i for i in m) for m in ms}
            s={sum(1<<i for i,v in enumerate(T) if all(a<=b for a,b in zip(x,v))) for x in V if sum(x)==lo};s.discard(0)
            expect={m for m in s if not any(m!=n and m&n==m for n in s)}
            require(actual==expect,'support oracle');cases+=1
    rng=random.Random(369);count=0
    for n in range(1,8):
        for _ in range(100):
            q=[rng.randrange(9) for i in range(n)];d=[rng.randrange(-9,10) for i in range(n)];M=list(range(n))
            upper=envelope(M,q,d);val,_=worst(M,q,d);require(upper==val,'fractional oracle')
            for x in product(range(2),repeat=n):
                require(sum(q[i]*x[i] for i in M)-abs(sum(d[i]*x[i] for i in M))<=upper,'subset oracle');points+=1
            count+=1
    require(envelope([0,1],[0,2],[2,0])==2,'signed full-mask counterexample')
    return dict(support_cases=cases,signed_fractional_cases=count,binary_subsets=points)

def main():
    s=pinned('jmd_monster_prime_exponents.txt',FIXTURE).decode().strip()
    rows=[tuple(int(s[i+j:i+j+2]) for j in range(0,30,2)) for i in range(0,len(s),30)]
    U=list(dict.fromkeys(rows));require((len(rows),len(U))==(194,170),'fixture dimension')
    a=json.loads(pinned('jmd_monster_window_dual_tight.json',TIGHT))['21'][0]
    b=json.loads(pinned('jmd_monster_price_discovery_receipt.json',DISCOVERY))['certificates']['21']
    ids,scale,pa,cliques,selected=a;require(not cliques and D%scale==0 and b['scale']==D and b['ids']==ids,'donor scope')
    require(len(pa)==len(ids)==len(b['prices']),'donor dimensions')
    A=dict(zip(ids,[x*(D//scale) for x in pa]));B=dict(zip(ids,b['prices']))
    if '--verify-donors' in sys.argv:
        from check_jmd_monster_implicit_dual import verify_dual
        for donor in (A,B):
            receipt=verify_dual([U[i] for i in ids],21,D,[donor[i] for i in ids])
            print(json.dumps({'separately_charged_donor':receipt}),flush=True)
    print(json.dumps({'controls':controls()}),flush=True)
    if '--discover' in sys.argv:
        A20,r=acquire(U,20,A,B);print(json.dumps(r),flush=True)
        B20,r=acquire(U,20,A,B,'direction',40.80);print(json.dumps(r),flush=True)
        _,r=acquire(U,19,A20,B20);print(json.dumps(r),flush=True)
    else:
        r=json.loads((P/'jmd_monster_signed_donor_receipt.json').read_text())
        require(r['fixture']==FIXTURE and r['donors']=={'tight':TIGHT,'discovery':DISCOVERY} and r['scale']==D,'receipt scope')
        records=r['records'];require([(q['id'],q['lo']) for q in records]==[('20a',20),('20b',20),('19',19)],'record order')
        saved={}
        for q in records:
            a,b=(A,B) if q['lo']==20 else (saved['20a'],saved['20b'])
            saved[q['id']],z=verify(U,q['lo'],a,b,q['rebate'],q);print(json.dumps(z),flush=True)
        require(records[-1]['lower']==796 and 1041-722-37-32+796==1046,'recursive regression')
        ordinary={}
        for z in r['ordinary']:
            lo=z['lo'];T=[v for v in U if sum(v)>=lo];w=z['weights']
            require(len(w)==len(T) and all(isinstance(x,int) and x>=0 for x in w),'ordinary weights')
            M,st=supports(T,lo)
            require(max(sum(w[i] for i in m) for m in M)<=D,'ordinary capacity')
            total=sum(w);lower=(total+D-1)//D
            require(total==z['total'] and lower==z['lower'],'ordinary receipt')
            ordinary[lo]=lower
            print(json.dumps(dict(ordinary=lo,lower=lower,stats=st)),flush=True)
        require(ordinary=={19:34,20:39} and 1041-722-37-32+763+ordinary[19]==r['global_lower']==1047,'disjoint regression')

if __name__=='__main__':main()
