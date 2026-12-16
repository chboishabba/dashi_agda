# Johl Brown / DASHI, ChatGPT-assisted. Joint demand packing dual.
# Linear programming proposes weights only; integer checker is authoritative.
import json,time,sys,random,itertools
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from check_pnp_bidi_star_transport_20261215 import replay
from check_pnp_bidi_star_projection_20261215 import bits,ids
P=Path(__file__).resolve().parent

def inventory(C,n,old,logs):
    rows=[((),tuple(j for j,c in enumerate(C) if r in c)) for r in range(n)]
    return list(dict.fromkeys(rows+[((),tuple(sorted(e))) for e in old]+[(tuple(a),tuple(b)) for z in logs for e in z['events'] for a,b in e.get('learned',[])]))

def project(C,n,clauses,Y,A):
    Y=set(Y);A=set(A);domain={};checks=0
    for i,(g,e) in enumerate(clauses):
        if not set(g)<=Y or Y.intersection(e):continue
        d=bits(A.intersection(e));checks+=1
        domain.setdefault(d,i)
    # Smaller domains suffice for the fractional relaxation, since x>=0.
    out=[]
    for d,i in sorted(domain.items(),key=lambda x:(x[0].bit_count(),x[0])):
        if not any(q&d==q for q,_ in out):out.append((d,i))
    return out,checks

def dual(C,n,clauses,Y,A,limit=.25):
    t=time.monotonic();A=sorted(A);dom,checks=project(C,n,clauses,Y,A);m=len(dom)
    if not m:return dict(status='NO_CERT',seconds=time.monotonic()-t,domains=0,checks=checks)
    if not dom[0][0]:
        i=dom[0][1];return dict(status='CERT',alpha=[[i,1]],beta=[],seconds=time.monotonic()-t,domains=m,checks=checks)
    # max sum(alpha)-sum(beta), alpha in [0,1], beta>=0, one constraint per live column.
    ix={j:i for i,j in enumerate(A)};rr=[];cc=[];vv=[]
    for k,(d,i) in enumerate(dom):
        for j in ids(d):rr.append(ix[j]);cc.append(k);vv.append(1.)
    for j in A:
        for r in C[j]:rr.append(ix[j]);cc.append(m+r);vv.append(-1.)
    mat=coo_matrix((vv,(rr,cc)),shape=(len(A),m+n)).tocsr()
    z=linprog(np.r_[-np.ones(m),np.ones(n)],A_ub=mat,b_ub=np.zeros(len(A)),bounds=[(0,1)]*m+[(0,None)]*n,method='highs',options={'time_limit':limit})
    base=dict(seconds=time.monotonic()-t,domains=m,checks=checks,nonzeros=len(vv),lpStatus=int(z.status),iterations=int(z.nit or 0))
    if not z.success or z.fun>=-1e-7:return dict(status='NO_CERT',**base)
    for scale in (1,2,4,16,256,65536):
        # Integer rounding may be numerically imperfect: exact repair + verifier.
        a=[max(0,round(float(v)*scale)) for v in z.x[:m]];b=[max(0,round(float(v)*scale)) for v in z.x[m:]]
        score={j:0 for j in A}
        for w,(d,i) in zip(a,dom):
            if w:
                for j in ids(d):score[j]+=w
        for j in A:
            v=score[j]-sum(b[r] for r in C[j])
            if v>0:b[min(C[j])]+=v
        if sum(a)>sum(b):
            return dict(status='CERT',alpha=[[i,w] for w,(_,i) in zip(a,dom) if w],beta=[[r,w] for r,w in enumerate(b) if w],**base)
    return dict(status='NO_CERT',**base)

def verify(C,n,clauses,Y,A,z):
    # Independent exact integers, full original columns. No LP output trusted.
    Y=set(Y);A=set(A);a=z['alpha'];b=z['beta'];assert a and len({i for i,w in a})==len(a) and len({r for r,w in b})==len(b)
    assert all(type(w) is int and w>0 and 0<=i<len(clauses) for i,w in a)
    assert all(type(w) is int and w>0 and 0<=r<n for r,w in b)
    G=set();score=[0]*len(C);cost=[0]*n
    for i,w in a:
        g,e=clauses[i];assert set(g)<=Y and not Y.intersection(e);G.update(g)
        for j in set(e):score[j]+=w
    for r,w in b:cost[r]=w
    d=[max(0,score[j]-sum(cost[r] for r in c)) for j,c in enumerate(C)]
    gap=sum(w for _,w in a)-sum(cost);assert gap>0 and all(d[j]==0 for j in A)
    # Exclude original conflicts with activation pins. All selected guard
    # columns are themselves unpaid-demand-free, hence have zero excess.
    paid={r for j in G for r in C[j]};D=[[j,v] for j,v in enumerate(d) if v>0 and not paid.intersection(C[j])]
    return dict(guard=sorted(G),deficit=D,gap=gap,alphaTerms=len(a),betaTerms=len(b))

def allcovers(C,n):
    S=list(map(set,C));post=[{j for j,c in enumerate(S) if r in c} for r in range(n)];out=[]
    def go(U,A,Y):
        if not U:out.append(frozenset(Y));return
        r=min(U,key=lambda r:len(post[r]&A))
        for j in post[r]&A:go(U-S[j],{k for k in A if not S[k]&S[j]},Y+[j])
    go(set(range(n)),set(range(len(C))),[]);return out

def controls():
    rng=random.Random(1597369);T=dict(sources=0,probes=0,certs=0,guardImplications=0,strict=0)
    # Deterministic strict Hall control: three demands require one of two rows.
    C=[[i,r,5+(i+r)%4] for i in range(3) for r in (3,4)]+[[5,6,7],[6,7,8],[5,7,8]];n=9
    E=inventory(C,n,[],[]);A=set(range(len(C)));z=dual(C,n,E,[],A);assert z['status']=='CERT';v=verify(C,n,E,[],A,z);assert not v['deficit'];assert all(any(not set(C[j])&set(C[k]) for j in range(2*i,2*i+2) for k in range(2*h,2*h+2)) for i,h in itertools.combinations(range(3),2));T['strict']+=1
    for _ in range(120):
        n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,14))];W=allcovers(C,n);E=inventory(C,n,[],[])
        # Generate additional globally valid guarded demands using the exact small oracle.
        # These are control fixtures, never actual-source proof advice.
        for _ in range(6):
            g=(rng.randrange(len(C)),);e=tuple(j for j in range(len(C)) if rng.randrange(2));
            if all(not set(g)<=w or set(e)&w for w in W):E.append((g,e))
        for k in range(4):
            Y=[];U=set(range(n))
            for j in range(len(C)):
                if rng.randrange(6)==0 and set(C[j])<=U:Y.append(j);U-=set(C[j])
            A={j for j,c in enumerate(C) if set(c)<=U and rng.randrange(4)}
            z=dual(C,n,E,Y,A);T['probes']+=1
            if z['status']=='CERT':
                v=verify(C,n,E,Y,A,z);T['certs']+=1
                assert not any(set(Y)<=w and w-set(Y)<=A for w in W)
                for w in W:
                    if set(v['guard'])<=w:assert sum(d for j,d in v['deficit'] if j in w)>=v['gap'];T['guardImplications']+=1
        T['sources']+=1
    return T

def states(C,n,bank,z,old):
    # Replay is performed before extracting any state; this extraction keeps
    # exact original bank, selected prefix, and live row conflict exclusions.
    assert z['mode']=='transport';replay(C,n,bank,z,old)
    S=list(map(set,C));E=z['events'];tr=z['trace'];clauses=list(dict.fromkeys((frozenset(),frozenset(e)) for e in old));out=[]
    def node(i,A,Y):
        a=tr[i];A=set(A);Y=list(Y)
        for e in E[a['first']:a['end']]:
            k=e['kind']
            if k in ('unit','clause-force'):
                j=e['j'];Y.append(j);A={h for h in A if not S[h]&S[j]}
            elif k=='projection':
                A-=set(e['deleted']);clauses.extend((frozenset(g),frozenset(p)) for g,p in e['learned'])
            elif k=='clause-delete':A.remove(e['j'])
        if 'pivot' in a:
            out.append(dict(node=i,A=sorted(A),Y=Y,pivot=a['pivot'],status=a['status']))
            for k in a['children']:
                j=tr[k]['choice'];node(k,{h for h in A if not S[h]&S[j]},Y+[j])
    A=set(bank);Y=[]
    for j in z['pins']:Y.append(j);A={h for h in A if not S[h]&S[j]}
    node(0,A,Y);return out

def actual():
    C=json.loads((P/'columns.json').read_text());old=json.loads((P/'selected_proofs.json').read_text())['clauses'];d=json.loads((P/'conditioned.json').read_text());logs=[json.loads((P/(tag+'-transport-10k.json')).read_text()) for tag in ('full','conditioned')];E=inventory(C,192,old,logs);out={};rng=random.Random(1597369)
    for tag,z,B in zip(('full','conditioned'),logs,(list(range(len(C))),d['bank'])):
        st=states(C,192,B,z,old);opened=[s for s in st if s['status']=='UNKNOWN'];closed=[s for s in st if s['status']=='REFUSED'];sample=opened+rng.sample(closed,min(64,len(closed)));events=[]
        for s in sample:
            # Include the residual itself and one pivot candidate, with exact conflict restriction.
            for j in [None]+[k for k in s['A'] if s['pivot'] in C[k]][:1]:
                Y=s['Y']+([] if j is None else [j]);A=set(s['A']) if j is None else {k for k in s['A'] if not set(C[k])&set(C[j])};r=dict(node=s['node'],open=s['status']=='UNKNOWN',pin=j,Y=Y,A=sorted(A))
                for mode,F in [('rows',E[:192]),('all',E)]:
                    p=dual(C,192,F,Y,A);r[mode]=p
                    if p['status']=='CERT':p['proof']=verify(C,192,F,Y,A,p)
                events.append(r)
        out[tag]=events
    return dict(clauses=len(E),events=out)
if __name__=='__main__':print(json.dumps(controls() if sys.argv[1]=='test' else actual()))
