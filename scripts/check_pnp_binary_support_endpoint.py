"""Original Boolean support from the existing signed ternary observer.
No isolation or model-count oracle. A zero upper mass is an EMPTY receipt;
noncompletion remains UNKNOWN. Capped logical ledger, not physical bit time.
"""
from fractions import Fraction as Q
from math import ceil,floor
from pnp_binary_joint_bounds import joint_child_bounds,conditional_child_bounds,safe_direction,BinaryAxisLedger,intersect_axes
from check_p0_signed_contrast_20261125 import cell,refine,canon,accepts,ContinuationAllowance


def child_bounds(lo,hi,parent_lower=0,parent_upper=None):
    # Delta2=-m, Delta0=3*c0-m, Delta1=3*c1-m.
    mlo=max(0,parent_lower,ceil(-hi[2]));mhi=floor(-lo[2])
    if parent_upper is not None:mhi=min(mhi,parent_upper)
    L=[max(0,ceil(Q(lo[d]+mlo)/3)) for d in (0,1)]
    U=[min(mhi,floor(Q(hi[d]+mhi)/3)) for d in (0,1)]
    a,b=L;u,v=U
    L=(max(a,mlo-v),max(b,mlo-u));U=(min(u,mhi-b),min(v,mhi-a))
    assert mlo<=mhi and all(0<=a<=b for a,b in zip(L,U))
    return L,U,mlo,mhi


def rational_receipt(xs):
    return tuple((Q(x).numerator,Q(x).denominator) for x in xs)


def direct(F,n,ledger,rows=(),target=(),split_budget=4,exact_probe_budget=0,cell_options=None,joint=False,cellwise=True,polarity_budget=0,polarity_width=4,polarity_constituents=None):
    """Return (WITNESS/EMPTY/UNKNOWN, original bits or None, receipts).
    All prefixes are original unit clauses. One observer query per bit,
    with optional refinement only when the existing bounds cannot progress.
    """
    F=tuple(tuple(c) for c in F);rows=tuple(tuple(r) for r in rows);target=tuple(target)
    if n<0 or len(rows)!=len(target) or any(len(r)!=n for r in rows) or any(not 1<=abs(l)<=n for c in F for l in c):raise ValueError('source')
    F=canon(F)
    opt={} if cell_options is None else dict(cell_options)
    if 'ledger' in opt or polarity_budget<0 or polarity_width<1 or (polarity_budget and not joint):raise ValueError('options')
    valid=lambda x:accepts(F,x) and tuple(sum(a*b for a,b in zip(r,x))%3 for r in rows)==target
    if n==0:return ('WITNESS',(),[]) if valid(()) else ('EMPTY',None,[])
    G=F;x=[];receipts=[];lower=int(joint);upper=1<<n;zero_possible=True
    for i in range(n):
        cols=tuple(tuple(r[j]%3 for r in rows)+(int(j==i),) for j in range(n))
        root=cell(G,cols,target,0,tuple(range(n)),Q(1),ledger=ledger,**opt)
        lo,hi=((Q(0),)*3,(Q(0),)*3) if root is None else (root[-2],root[-1])
        if joint:
            # Keep zero separate from the inherited positive slice. No
            # claim of root inhabitation is needed for a safe restriction.
            axes=None
            if cellwise:
                axis_ledger=BinaryAxisLedger()
                if root is not None:axis_ledger.account(root,1)
                axes=axis_ledger.bounds()
            read=lambda a,b:conditional_child_bounds(a,b,lower,upper,zero_possible,1<<(n-i-1),axes)
            zero,pos=read(lo,hi);splits=0
            if pos is not None and safe_direction(pos) is None and root is not None and (split_budget or exact_probe_budget):
                def enough(a,b,cell_axes=None):
                    nonlocal axes
                    if cellwise:axes=intersect_axes(axes,cell_axes)
                    z,p=read(a,b)
                    return p is None or safe_direction(p) is not None
                lo,hi,_,splits=refine([root],-Q(1),split_budget,exact_probe_budget=exact_probe_budget,ledger=ledger,cell_options=opt,stop_when=enough,binary_axis=cellwise)
                zero,pos=read(lo,hi)
            polarity=None
            if pos is not None and safe_direction(pos) is None and polarity_budget:
                reserve=min(polarity_budget,ledger.left)
                if reserve:
                    assert ledger.reserve('productive_polarity',reserve)
                    from check_pnp_conditional_autarky import productive_polarity
                    polarity=productive_polarity(G,n,i,rows,reserve,polarity_width,**(
                        {} if polarity_constituents is None else {'constituents':polarity_constituents}))
                    assert polarity['used']<=reserve
                    if polarity['status']=='EMPTY':
                        if not zero:raise AssertionError('inconsistent positive parent')
                        pos=None
                    elif polarity['status']=='PRODUCTIVE':
                        b=polarity['bit'];rho=Q(*polarity['ratio']);L,U,mlo,mhi=pos
                        L=tuple(max(L[d],ceil(rho*mlo)) if d==b else L[d] for d in range(2))
                        mlo=max(mlo,sum(L))
                        if mlo>mhi or any(a>b for a,b in zip(L,U)):
                            if not zero:raise AssertionError('inconsistent positive parent')
                            pos=None
                        else:pos=L,U,mlo,mhi
            if pos is None:
                receipts.append(dict(i=i,lo=(0,0),hi=(0,0),parent=(0,0),chosen=None,splits=splits,reserved=ledger.total-ledger.left,zero_possible=True,positive=None,contrast_lo=rational_receipt(lo),contrast_hi=rational_receipt(hi),axes=axes,polarity=polarity))
                return 'EMPTY',None,receipts
            L,U,mlo,mhi=pos;d=safe_direction(pos)
            hat=None
            if d is not None:
                sign=1 if d==0 else -1
                if polarity is not None and polarity['status']=='PRODUCTIVE' and polarity['bit']==d:
                    p,q=polarity['ratio'];hat=(sign*p,q)
                else:hat=(sign,mhi)
            receipts.append(dict(i=i,lo=(0,0) if zero else L,hi=U,parent=(0 if zero else mlo,mhi),chosen=d,splits=splits,reserved=ledger.total-ledger.left,zero_possible=zero,positive=pos,normalized_hat=hat,contrast_lo=rational_receipt(lo),contrast_hi=rational_receipt(hi),axes=axes,polarity=polarity))
            if d is None:return 'UNKNOWN',None,receipts
            zero_possible=zero
        else:
            L,U,mlo,mhi=child_bounds(lo,hi,lower,upper);splits=0
            if mhi and not max(L) and root is not None and (split_budget or exact_probe_budget):
                lo,hi,_,splits=refine([root],-Q(1),split_budget,exact_probe_budget=exact_probe_budget,ledger=ledger,cell_options=opt)
                L,U,mlo,mhi=child_bounds(lo,hi,lower,upper)
            d=max(range(2),key=lambda j:(L[j],-j)) if max(L)>0 else None
            receipts.append(dict(i=i,lo=L,hi=U,parent=(mlo,mhi),chosen=d,splits=splits,reserved=ledger.total-ledger.left))
            if mhi==0:
                assert i==0,'certified inhabited prefix became empty'
                return 'EMPTY',None,receipts
            if d is None:return 'UNKNOWN',None,receipts
        x.append(d);lower,upper=L[d],U[d];G=canon(G+((i+1 if d else -i-1,),))
    x=tuple(x)
    if joint and not valid(x):
        if not zero_possible:raise AssertionError('certified inhabited prefix failed original verification')
        receipts[-1]['terminal_rejected']=True
        return 'EMPTY',None,receipts
    assert valid(x)
    return 'WITNESS',x,receipts


def classify(F,n,ledger,known=None,**kw):
    """Clipped support: EMPTY, SINGLETON, MULTIPLE, UNKNOWN.
    A verified original anchor is enough to start. A blocker deletes
    exactly that witness. No noncompletion is interpreted as singleton.
    """
    F=tuple(tuple(c) for c in F);rows=kw.get('rows',());target=tuple(kw.get('target',()))
    if known is None:
        status,x,first=direct(F,n,ledger,**kw)
        if status!='WITNESS':return status,(),(first,[])
    else:
        x=tuple(known);first=[]
        if len(x)!=n or any(a not in (0,1) for a in x) or not accepts(F,x) or tuple(sum(a*b for a,b in zip(r,x))%3 for r in rows)!=target:raise ValueError('anchor')
    blocker=tuple(-i-1 if a else i+1 for i,a in enumerate(x))
    status,y,second=direct(F+(blocker,),n,ledger,**kw)
    if status=='EMPTY':return 'SINGLETON',(x,),(first,second)
    if status=='WITNESS':
        assert x!=y
        return 'MULTIPLE',(x,y),(first,second)
    return 'UNKNOWN',(x,),(first,second)


def identity_isolation(x):
    """Existing Toeplitz indexing A[i,j]=p[n-1+i-j], target b=A*x."""
    n=len(x)
    if not n:return (),()
    if any(a not in (0,1) for a in x):raise ValueError('bits')
    return (0,)*(n-1)+(1,)+(0,)*(n-1),tuple(x)


def guarded(F,n):
    """Actual known-anchor construction; no aux bits needed for CNF.
    selector is variable n+1. Residual selector 1 preserves F.
    """
    s=n+1
    return canon(tuple((s,-i-1) for i in range(n))+tuple((-s,)+tuple(c) for c in F))
