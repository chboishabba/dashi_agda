"""One endpoint scheduler for the original Boolean source.
Full reservation of each attempted route; declared units, NOT physical time.
Legacy exact EMPTY is distinct from witness-only completion.
"""
from check_pnp_binary_support_endpoint import direct,identity_isolation
from check_p0_signed_contrast_20261125 import accepts,ContinuationAllowance

def solve(F,n,cap,*,legacy=True,shares=None,direct_options=None,local=True,screened=True,conditional=True,resume_binary=False,owner_budget=0,owner_delayed_root=False,owner_collective_exchange=False,owner_hall_exchange=False):
    if min(n,cap,owner_budget)<0:raise ValueError('budget/source')
    F=tuple(tuple(c) for c in F)
    if any(not 1<=abs(l)<=n for c in F for l in c):raise ValueError('literal')
    opt={} if direct_options is None else dict(direct_options)
    if opt.get('rows') or opt.get('target'):raise ValueError('CNF-only dispatcher; use typed binary receiver for affine rows')
    shares=(cap//2,cap//4,cap-cap//2-cap//4) if shares is None else tuple(shares)
    if len(shares)!=3 or min(shares)<0 or sum(shares)>cap:raise ValueError('shares')
    receipts=[];remaining=cap;original_F=F;original_n=n;prefix=()
    def reserve(name,k):
        nonlocal remaining
        assert 0<=k<=remaining
        remaining-=k
        d=dict(route=name,allocated=k);receipts.append(d);return d
    def finish(status,x):
        if status=='WITNESS':
            assert len(x)==n and all(v in (0,1) for v in x) and accepts(F,x)
            x=prefix+tuple(x)
            assert len(x)==original_n and accepts(original_F,x)
        else:assert x is None
        assert sum(r['allocated'] for r in receipts)+remaining==cap
        return status,x,dict(total=cap,left=remaining,attempts=receipts)
    d=reserve('binary',shares[0]);ledger=ContinuationAllowance(shares[0])
    status,x,rec=direct(F,n,ledger,**opt)
    d.update(status=status,actual_reserved=ledger.total-ledger.left,queries=rec,baseline_cells=ledger.baseline_cells,boundary_attempts=ledger.boundary_attempts)
    if status!='UNKNOWN':return finish(status,x)
    if resume_binary:
        # Every recorded choice of direct preserves original existence;
        # UNKNOWN denotes only a missing next choice, not invalid history.
        chosen=tuple(r['chosen'] for r in rec if r['chosen'] is not None)
        assert all(r['i']==i and r['chosen']==b for i,(r,b) in enumerate(zip(rec,chosen)))
        if chosen:
            k=len(chosen);bill=1+n+sum(1+len(c) for c in F)
            if ledger.reserve('binary_prefix_handoff',bill):
                prefix=chosen
                F=tuple(tuple((abs(l)-k)*(1 if l>0 else -1) for l in c if abs(l)>k)
                        for c in F if not any(abs(l)<=k and prefix[abs(l)-1]==int(l>0) for l in c))
                n-=k
                d.update(prefix=prefix,residual_n=n,handoff=bill,actual_reserved=ledger.total-ledger.left)
            else:d.update(handoff_refused=True)
    G=F;patch={};conditional_patches=[];local_cap=shares[1]//4 if local else 0
    if local_cap:
        from check_pnp_local_autarky import descend
        d=reserve('local-autarky',local_cap)
        status,x,G,patch,used,steps=descend(F,n,local_cap//2 if conditional else local_cap)
        d.update(status=status,used=used,patch=patch,steps=steps)
        if status!='UNKNOWN':return finish(status,x)
        if conditional:
            from check_pnp_conditional_autarky import descend as conditional_descend
            status,x,G,conditional_patches,used2=conditional_descend(G,n,local_cap-used)
            assert used+used2<=local_cap
            d.update(conditional_status=status,conditional_used=used2,conditional_eliminated=sum(len(P['D']) for P in conditional_patches))
            if status=='EMPTY':return finish(status,None)
            if status=='WITNESS':
                from check_pnp_local_autarky import reopen
                return finish(status,reopen(F,n,patch,x))
    def lift(x):
        if x is None:return None
        from check_pnp_conditional_autarky import lift as conditional_lift
        from check_pnp_local_autarky import reopen
        return reopen(F,n,patch,conditional_lift(conditional_patches,x))
    owner_cap=min(owner_budget,shares[1]-local_cap)
    if owner_cap:
        from check_pnp_mixed_source_adapter import owner_original
        d=reserve('owner-original',owner_cap)
        q=owner_original(G,n,owner_cap,delayed_root=owner_delayed_root,collective_exchange=owner_collective_exchange,hall_exchange=owner_hall_exchange)
        d.update(status=q['status'],used=q['used'],producer=q.get('producer'),reason=q.get('reason'))
        if q['status']=='WITNESS':return finish('WITNESS',lift(q['witness']))
    if legacy:
        d=reserve('normal-quotient-portfolio',shares[1]-local_cap-owner_cap)
        from check_p0_correlated_marginal_20261126 import portfolio
        try:y,done,route=portfolio(n,(),G,shares[1]-local_cap-owner_cap)
        except RecursionError:y,done,route=None,False,'recursion-refusal'
        status='WITNESS' if y is not None else 'EMPTY' if done else 'UNKNOWN'
        d.update(status=status,inner_route=route)
        if status!='UNKNOWN':return finish(status,lift(tuple((y>>i)&1 for i in range(n)) if y is not None else None))
    d=reserve('signed-seed',shares[2]);per=shares[2]//(n+1)
    if screened and shares[2]:
        from check_pnp_scale_gate import screened_search
        x,s,rec=screened_search(G,n,shares[2],screen_cap=min(4096,shares[2]//16))
        d.update(screen=s)
        per=s.get('per_scale',0)
    else:
        from check_pnp_constructive_descent import search
        x,rec=search(G,n,per)
    assert sum(a['reserved'] for a in rec)<=shares[2]
    d.update(status='WITNESS' if x is not None else 'UNKNOWN',per_scale=per,scales=rec)
    return finish(d['status'],lift(x))

def classify(F,n,cap,known=None,**options):
    F=tuple(tuple(c) for c in F)
    if n<0 or cap<0 or any(not 1<=abs(l)<=n for c in F for l in c):raise ValueError('source')
    # One outer reservation; anchor callers can give the entire cap to the puncture.
    if 'shares' in options:raise ValueError('classification allocates its own shares')
    if known is None:
        first=cap//2;status,x,rec=solve(F,n,first,**options)
        if status!='WITNESS':return status,(),(rec,)
    else:
        first=0;x=tuple(known);rec=None
        if len(x)!=n or any(v not in (0,1) for v in x) or not accepts(F,x):raise ValueError('anchor')
    block=tuple(-i-1 if a else i+1 for i,a in enumerate(x))
    status,y,tail=solve(F+(block,),n,cap-first,**options)
    if status=='EMPTY':return 'SINGLETON',(x,),(rec,tail)
    if status=='WITNESS':
        assert x!=y;return 'MULTIPLE',(x,y),(rec,tail)
    return 'UNKNOWN',(x,),(rec,tail)
