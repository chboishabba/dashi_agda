"""Source-checked sparse-tree and complementary decision diagnostics, no Clay claim."""
import json,signal,sys,time,hashlib
from collections import defaultdict,Counter
from itertools import product,combinations
from random import Random
from pathlib import Path
from check_pnp_width_scaling_20261129 import cases,valid,Z3,frontier
from check_pnp_affine_normal_components import Budget,Exhausted
import check_pnp_normal_marked_mass as marked
from check_pnp_sparse_tree_20261129 import graph,order,minor_lower,sparse_tree

class Deadline(Exception):pass
def alarm(*args):raise Deadline()
def timed(f,seconds):
    t=time.perf_counter();signal.setitimer(signal.ITIMER_REAL,seconds)
    try:q=f()
    except Deadline:q={'status':'TIME_REFUSAL'}
    except Exhausted:q={'status':'WORK_REFUSAL'}
    finally:signal.setitimer(signal.ITIMER_REAL,0)
    return dict(q,ms=1000*(time.perf_counter()-t))

def tree_run(n,F,kind):
    H=tuple((sum(1<<(l-1) for l in c),1) for c in F) if kind=='x3c' else ()
    O=tuple(tuple((1<<(l-1),0) for l in c) for c in F) if kind=='x3c' else ()
    G=tuple(tuple((1<<(abs(l)-1),int(l<0)) for l in c) for c in F) if kind!='x3c' else ()
    metrics={};old=marked.tree
    def builder(d,f,B):
        t=time.perf_counter();root,boundary,space=sparse_tree(d,f,B);stack=[root];w=0
        while stack:
            a,l,r=stack.pop();w=max(w,len(boundary(a)))
            if l is not None:stack.extend((l,r))
        metrics.update(tree_width=w,tree_ms=1000*(time.perf_counter()-t),tree_work=200000000-B.left)
        if w>16:raise Exhausted()
        return root,boundary,space
    marked.tree=builder
    try:q=timed(lambda:marked.marked_count(n,H,G,O,tuple(1<<i for i in range(n)),200000000,max_width=16),1)
    finally:marked.tree=old
    if q['status']=='UNKNOWN':q['status']='WIDTH_REFUSAL' if metrics.get('tree_width',0)>16 else 'WORK_REFUSAL'
    if q['status'] in ('EMPTY','WITNESS'):
        for i,cs in enumerate(q['marginals']):
            assert sum(c for c,x in cs)==q['count']
            for b,(c,x) in enumerate(cs):
                if c:assert valid(F,x,kind) and x>>i&1==b
        if q['count']:assert valid(F,q['witness'],kind)
    q.pop('marginals',None);return dict(q,**metrics)

def xor_clauses(ids,b):
    return tuple(tuple(-i if v else i for i,v in zip(ids,x)) for x in product((0,1),repeat=len(ids)) if sum(x)%2!=b)

def xor_source(F,n):
    """Recognize complete XOR truth-table groups (arity <=3); verify a row combination."""
    by=defaultdict(set)
    for c in F:
        if len(c)>3 or len({abs(l) for l in c})!=len(c):return {'status':'RESIDUAL'}
        by[tuple(sorted(map(abs,c)))].add(tuple(sorted(c,key=abs)))
    rows=[]
    for ids,cs in sorted(by.items()):
        for b in (0,1):
            if cs==set(xor_clauses(ids,b)):rows.append((sum(1<<(i-1) for i in ids),b));break
        else:return {'status':'RESIDUAL'}
    B={};ops=0
    for i,(a,b) in enumerate(rows):
        s=1<<i
        while a:
            p=a.bit_length()-1
            if p not in B:B[p]=(a,b,s);break
            u,v,w=B[p];a^=u;b^=v;s^=w;ops+=1
        if not a and b:
            a0=b0=0
            for j,(u,v) in enumerate(rows):
                if s>>j&1:a0^=u;b0^=v
            assert a0==0 and b0==1
            return dict(status='EMPTY',certificate=str(s),equations=len(rows),row_xors=ops)
    x=0
    for p,(a,b,s) in sorted(B.items()):
        if (a&x).bit_count()%2!=b:x|=1<<p
    assert valid(F,x,'3sat')
    return dict(status='WITNESS',witness=str(x),equations=len(rows),row_xors=ops)

def hall_source(F,n):
    """Recognize disjoint positive rows and disjoint complete exclusion cliques."""
    P=[];G=[set() for _ in range(n+1)]
    for c in F:
        if c and all(l>0 for l in c):P.append(set(c))
        elif len(c)==2 and c[0]<0 and c[1]<0 and c[0]!=c[1]:a,b=map(abs,c);G[a].add(b);G[b].add(a)
        else:return {'status':'RESIDUAL'}
    if sum(map(len,P))!=n or set().union(*P)!=set(range(1,n+1)):return {'status':'RESIDUAL'}
    todo=set(range(1,n+1));groups=[];which={}
    while todo:
        v=min(todo);s={v}|G[v]
        if any(G[a]!=s-{a} for a in s):return {'status':'RESIDUAL'}
        j=len(groups);groups.append(s);todo-=s
        for a in s:which[a]=j
    adj=[{which[a]:a for a in sorted(r)} for r in P];match={}
    def aug(i,seen):
        for j in sorted(adj[i]):
            if j in seen:continue
            seen.add(j)
            if j not in match or aug(match[j],seen):match[j]=i;return True
        return False
    for i in range(len(P)):
        if not aug(i,set()):
            L={i};R=set();stack=[i]
            while stack:
                p=stack.pop()
                for j in adj[p]:
                    if j in R:continue
                    R.add(j);assert j in match
                    if match[j] not in L:L.add(match[j]);stack.append(match[j])
            assert set().union(*(set(adj[p]) for p in L))==R and len(L)>len(R)
            return dict(status='EMPTY',left=sorted(L),right=sorted(R),rows=len(P),cliques=len(groups))
    x=sum(1<<(adj[i][j]-1) for j,i in match.items());assert valid(F,x,'3sat')
    return dict(status='WITNESS',witness=str(x),rows=len(P),cliques=len(groups))

def new_cases():
    for n in (200,300,400):
        for planted in (False,True):
            for i in range(4):
                r=Random(520000+n*100+10*int(planted)+i);w=[r.randrange(2) for _ in range(n)];F=[]
                for _ in range(round(4.26*n)):
                    c=tuple(j*r.choice((-1,1)) for j in r.sample(range(1,n+1),3))
                    if planted and not any(w[abs(l)-1]==int(l>0) for l in c):c=(-c[0],)+c[1:]
                    F.append(c)
                yield f'large_{n}_{int(planted)}_{i}','3sat',n,planted,tuple(F)
    # Random cubic Hamiltonian graphs: cycle + random nonadjacent matching.
    # No expansion theorem or spectral certificate asserted for these samples.
    for v in (12,24,48,96,192):
        r=Random(520100+v)
        while True:
            p=list(range(v));r.shuffle(p);M=[tuple(sorted(p[j:j+2])) for j in range(0,v,2)]
            if all((b-a)%v not in (1,v-1) for a,b in M):break
        E=[tuple(sorted((i,(i+1)%v))) for i in range(v)]+M
        inc=[tuple(j+1 for j,e in enumerate(E) if i in e) for i in range(v)]
        for odd in (0,1):
            F=tuple(c for i,ids in enumerate(inc) for c in xor_clauses(ids,int(i==0 and odd)))
            yield f'tseitin_{v}_{odd}','tseitin',len(E),not odd,F
        # Replace each ternary parity by two arity<=3 parity equations,
        # retaining a fresh auxiliary, no side metadata in the recognizer.
        for odd in (0,1):
            F=[]
            for i,(a,b,c) in enumerate(inc):
                z=len(E)+i+1;F+=xor_clauses((a,b,z),0)+xor_clauses((c,z),int(i==0 and odd))
            yield f'gadget_{v}_{odd}','gadget',len(E)+v,not odd,tuple(F)
    for h in (4,6,8,10,12):
        for extra in (0,1):
            p=h+extra;n=p*h;F=[tuple(i*h+j+1 for j in range(h)) for i in range(p)]
            F += [(-i*h-j-1,-k*h-j-1) for j in range(h) for i,k in combinations(range(p),2)]
            yield f'php_{h}_{extra}','php',n,not extra,tuple(F)

def main():
    signal.signal(signal.SIGALRM,alarm);Z=Z3();source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();out=Path(sys.argv[1]);seen=set()
    if out.exists():
        for r in map(json.loads,out.read_text().splitlines()):assert r['script_sha256']==source;seen.add(r['id'])
    old={r['id']:r for r in map(json.loads,Path(sys.argv[2]).read_text().splitlines())}
    with out.open('a',buffering=1) as f:
        for name,kind,n,planted,F in list(cases())+list(new_cases()):
            if name in seen:continue
            s=hashlib.sha256(json.dumps(F,separators=(',',':')).encode()).hexdigest()
            z=old[name]['z3'] if name in old else Z.solve(n,F,'x3c' if kind=='x3c' else '3sat')
            if name in old:assert s==old[name]['source_sha256']
            def geom():
                B=Budget(100000000);G=graph(n,[set(abs(l)-1 for l in c) for c in F],B);o,w=order(G,B);lo=minor_lower(G,B);assert lo<=w
                return dict(status='MEASURED',primal_upper=w,primal_lower=lo,work=100000000-B.left)
            g=timed(geom,1)
            q=tree_run(n,F,kind) if name in old else {'status':'NOT_RUN'}
            a=timed(lambda:xor_source(F,n) if kind in ('tseitin','gadget') else hall_source(F,n),1) if kind in ('tseitin','gadget','php') else {'status':'NOT_RUN'}
            for r in (q,a):
                if r['status'] in ('WITNESS','EMPTY') and z['status']!='unknown':assert (r['status']=='WITNESS')==(z['status']=='sat'),name
                if planted:assert r['status']!='EMPTY',name
            if name in old and q['status'] in ('WITNESS','EMPTY') and old[name]['frontier']['status']!='CENSORED':assert q['count']==int(old[name]['frontier']['count'])
            f.write(json.dumps(dict(id=name,kind=kind,n=n,m=len(F),script_sha256=source,source_sha256=s,geometry=g,marked=q,algebra=a,z3=z),separators=(',',':'))+'\n')
    R=list(map(json.loads,out.read_text().splitlines()));print('cases',len(R),'sha256',source)
    for k in sorted(set(r['kind'] for r in R)):
        A=[r for r in R if r['kind']==k];print(k,len(A),'marked',dict(Counter(r['marked']['status'] for r in A)),'algebra',dict(Counter(r['algebra']['status'] for r in A)),'z3',dict(Counter(r['z3']['status'] for r in A)))
    # Removing a parity clause invalidates its exact recognition; deleting
    # a hole edge destroys the clique certificate. Never promote residual.
    F=xor_clauses((1,2,3),1);assert xor_source(F[:-1],3)['status']=='RESIDUAL'
    F=((1,2),(3,4),(-1,-3),(-2,-4));assert hall_source(F,4)['status']=='WITNESS'
    F=((1,2),(3,4),(5,6),(-1,-3),(-1,-5),(-3,-5),(-2,-4),(-2,-6),(-4,-6));assert hall_source(F,6)['status']=='EMPTY' and hall_source(F[:-1],6)['status']=='RESIDUAL'
if __name__=='__main__':main()
