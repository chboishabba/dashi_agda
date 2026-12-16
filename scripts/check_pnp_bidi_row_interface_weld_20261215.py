"""Exact boundary-table to original middle SAT weld, with original readback.
Unverified SAT UNSAT is never an original refusal. Classical reduced OBDD.
"""
import collections,itertools,json,random,sys,time
from check_pnp_bidi_row_interface_20261215 import *
from check_pnp_bidi_adaptive_lifted_master_20261214 import SAT

def diagram(masks,rows):
    # Node 0=false, 1=true; each internal node (row,low,high). All masks
    # are explicit and retain original row addresses. Merge equal subgraphs.
    unique={};nodes=[None,None]
    def go(ms,i):
        if not ms:return 0
        if i==len(rows):return 1
        r=rows[i];b=1<<r;low=go(tuple(m for m in ms if not m&b),i+1);high=go(tuple(m for m in ms if m&b),i+1)
        if low==high:return low
        key=(r,low,high)
        if key not in unique:unique[key]=len(nodes);nodes.append(key)
        return unique[key]
    return go(tuple(masks),0),nodes

def diagram_read(d,m):
    root,nodes=d
    while root>1:
        r,l,h=nodes[root];root=h if m>>r&1 else l
    return bool(root)

def table_chart(masks,rows):
    # Preserve actual pivot row bits, not anonymous affine coordinates.
    if not masks:return set(),[],{}
    anchor=min(masks);D=basis(m^anchor for m in masks);pivots=sorted(D);G={}
    for p in pivots:
        v=D[p]
        for q,g in G.items():
            if v>>q&1:v^=g
        G[p]=v
    Pm=bits(pivots);base=anchor
    for p,g in G.items():
        if base>>p&1:base^=g
        assert g&Pm==1<<p
    assert not base&Pm
    projected={m&Pm for m in masks};assert len(projected)==len(masks)
    rebuilt=set()
    for a in projected:
        v=base
        for p in ids(a):v^=G[p]
        rebuilt.add(v)
    assert rebuilt==set(masks)
    forms={r:(bool(base>>r&1),[p for p,g in G.items() if g>>r&1]) for r in rows if r not in G}
    return projected,pivots,forms


def boundary(z):
    L={0};R={0};left=[];right=[]
    for e in z['records']:
        if not e['complete']:continue
        if e['side']=='L':left.append((e['index'],L));L=set(e['masks'])
        else:right.append((e['index'],R));R=set(e['masks'])
    return L,R,left,right

def readback(C,n,bank,z,l,r,mid):
    # Reconstruct using original incidence and recorded complete sets, not
    # SAT auxiliary assignments or a presumed unique predecessor.
    M,U,A,o,K,F=chart(C,n,bank,z['pins'],z['policy']);L,R,left,right=boundary(z);assert l in L and r in R;W=list(z['pins'])+list(mid);x=l
    for i,old in reversed(left):
        b=1<<o[i];found=False
        if x|b in old and not x&b:x|=b;continue
        for j in K[i]:
            f=M[j]^b
            if x&f==f and x^f in old:x^=f;W.append(j);found=True;break
        assert found
    assert x==0;x=r
    for i,old in reversed(right):
        b=1<<o[i];found=False
        if x&b and x^b in old:x^=b;continue
        for j in K[i]:
            if not x&M[j] and (x|(M[j]^b)) in old:x|=M[j]^b;W.append(j);found=True;break
        assert found
    assert x==0;assert len(W)==len(set(W)) and set(W)<=set(bank);assert sorted(r for j in W for r in C[j])==list(range(n));return sorted(W)

def solve_middle(C,n,bank,z,mode='weld',limit=10000000,seconds=12):
    start=time.monotonic();assert mode in ('direct','weld','chart');verify(C,n,bank,z);M,U,A,o,K,F=chart(C,n,bank,z['pins'],z['policy']);lo=z['T']['left'];hi=z['T']['right'];L,R,left,right=boundary(z)
    if z['status']!='UNKNOWN':return dict(mode=mode,status=z['status'],witness=z['witness'],source='independent frontier',seconds=time.monotonic()-start)
    if mode=='direct':lo=0;hi=len(o);L=R={0}
    mid=[j for K0 in K[lo:hi] for j in K0];ix={j:i for i,j in enumerate(mid)};v=len(mid);lrows=list(ids(F[lo]));rrows=list(ids(F[hi]));li={r:v+i for i,r in enumerate(lrows)};v+=len(li);ri={r:v+i for i,r in enumerate(rrows)};v+=len(ri)
    lp,lr,lf=table_chart(L,lrows) if mode=='chart' else (L,lrows,{})
    rp,rr,rf=table_chart(R,rrows) if mode=='chart' else (R,rrows,{})
    dl=diagram(lp,lr);dr=diagram(rp,rr);ln={k:v+k for k in range(len(dl[1]))};v+=len(ln);rn={k:v+k for k in range(len(dr[1]))};v+=len(rn);extra=v;helpers=sum(max(0,len(ps)-2) for c,ps in list(lf.values())+list(rf.values()));v+=helpers;s=SAT(v);literals=0
    def add(c):
        nonlocal literals
        s.add(c);literals+=len(c)
    def encode(d,vi,ni):
        root,nodes=d;add([(ni[0],False)]);add([(ni[1],True)]);add([(ni[root],True)])
        for k,(r,a,b) in enumerate(nodes[2:],2):
            x=vi[r];h=ni[b];l=ni[a];y=ni[k]
            add([(x,False),(h,False),(y,True)]);add([(x,False),(h,True),(y,False)])
            add([(x,True),(l,False),(y,True)]);add([(x,True),(l,True),(y,False)])
    encode(dl,li,ln);encode(dr,ri,rn)
    def inv(a):return a[0],not a[1]
    def xor(a,b,c):
        add([inv(a),inv(b),inv(c)]);add([a,b,inv(c)]);add([a,inv(b),c]);add([inv(a),b,c])
    def readback_rows(forms,vi):
        nonlocal extra
        for r,(c,ps) in forms.items():
            q=(vi[r],not c);pp=[(vi[p],True) for p in ps]
            if not pp:add([inv(q)])
            elif len(pp)==1:add([inv(pp[0]),q]);add([pp[0],inv(q)])
            else:
                x=pp[0]
                for p in pp[1:-1]:
                    y=(extra,True);extra+=1;xor(x,p,y);x=y
                xor(x,pp[-1],q)
    readback_rows(lf,li);readback_rows(rf,ri);assert extra==v
    # Each unresolved original row must have exactly one payment. Beyond
    # the right cut, a negative right mask bit represents the suffix payment.
    for i,r in enumerate(o[lo:],lo):
        c=[(ix[j],True) for j in mid if r in C[j]]
        if r in li:c.append((li[r],True))
        if i>=hi:
            if r not in ri:
                for x,b in c:add([(x,not b)])
                continue
            c.append((ri[r],False))
        add(c)
        for (a,b),(x,y) in itertools.combinations(c,2):add([(a,not b),(x,not y)])
    try:r,model,clock,stat,reason=s.check(limit,max(1,int(1000*(seconds-(time.monotonic()-start)))))
    finally:s.close()
    W=None
    if r==1:
        model=set(model);w=[j for j in mid if ix[j] in model];l=bits(r for r,i in li.items() if i in model);rr_mask=bits(r for r,i in ri.items() if i in model);assert l in L and rr_mask in R
        W=sorted(list(z['pins'])+w) if mode=='direct' else readback(C,n,bank,z,l,rr_mask,w)
        assert len(W)==len(set(W)) and set(W)<=set(bank);assert sorted(r for j in W for r in C[j])==list(range(n))
    return dict(mode=mode,status='WITNESS' if r==1 else 'UNSAT_UNVERIFIED' if r==-1 else 'UNKNOWN',witness=W,source='middle SAT',left=lo,right=hi,midColumns=len(mid),interfaceBits=len(li)+len(ri),tableStates=len(L)+len(R),diagramNodes=len(ln)+len(rn)-4,chartBits=len(lr)+len(rr),xorHelpers=helpers,vars=v,clauses=s.count,literals=literals,rlimit=clock,reason=reason,seconds=time.monotonic()-start)

def controls():
    rng=random.Random(369);T=collections.Counter()
    for _ in range(120):
        n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,14))];B={j for j in range(len(C)) if rng.randrange(5)};full=[]
        for a in range(1<<len(C)):
            T['subsets']+=1;w=list(ids(a))
            if set(w)<=B and sorted(r for j in w for r in C[j])==list(range(n)):full.append(w)
        # Cap the frontier so that an unresolved middle really is exercised.
        z=solve(C,n,B,(),'greedy','bidi',1,10,1,False);verify(C,n,B,z)
        for mode in ('direct','weld','chart'):
            a=solve_middle(C,n,B,z,mode,1000000,2);assert a['status']==('WITNESS' if full else 'REFUSED' if z['status']=='REFUSED' else 'UNSAT_UNVERIFIED'),(z,a);T['comparisons']+=1;T[a['status']]+=1;T['middleCalls']+=a['source']=='middle SAT'
        M,U,A,o,K,F=chart(C,n,B,(),'greedy');L,R,_,_=boundary(z)
        for masks,t in ((L,z['T']['left']),(R,z['T']['right'])):
            rows=list(ids(F[t]));d=diagram(masks,rows)
            for i in range(1<<len(rows)):
                m=bits(r for k,r in enumerate(rows) if i>>k&1);assert diagram_read(d,m)==(m in masks);T['diagramAssignments']+=1
            pp,pr,forms=table_chart(masks,rows);pd=diagram(pp,pr)
            for i in range(1<<len(pr)):
                a=bits(r for k,r in enumerate(pr) if i>>k&1);m=a
                for r,(c,ps) in forms.items():
                    if c^bool((bits(ps)&a).bit_count()%2):m|=1<<r
                assert diagram_read(pd,a)==(m in masks);T['chartAssignments']+=1
        T['sources']+=1
    return dict(T)
if __name__=='__main__':
    if sys.argv[1]=='test':print(json.dumps(controls()));sys.exit()
    C=json.loads((P/'columns.json').read_text());tag=sys.argv[1];z=json.loads((P/(tag+'-interface.json')).read_text())[0];scope=z['scope'];B=set(scope['A'])|set(scope['Y']);a=z['bidi-greedy-affine'];verify(C,192,B,a);out=[solve_middle(C,192,B,a,m) for m in ('direct','weld','chart')];(P/(tag+'-middle.json')).write_text(json.dumps(out));print(json.dumps(out),flush=True)
