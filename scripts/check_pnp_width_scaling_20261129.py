"""Width scaling: source-factor frontier, normal rank diagnostic, Z3 decision.
JSONL checkpoint; run with assertions and timeout 90s.
"""
import ctypes as C
import ctypes.util
import hashlib,json,re,sys,time
from pathlib import Path
from random import Random
from statistics import median
CAP=100000
TREE_CAP=30000
TIMEOUT=500
S30=[(2,10,15),(7,9,12),(3,4,14),(0,6,16),(1,5,13),(8,11,17),(9,15,16),(0,8,14),(2,6,17),(5,10,13),(1,3,12),(4,7,11),(3,11,12),(1,2,6),(0,7,14),(4,9,15),(10,13,17),(5,8,16),(0,1,14),(4,9,16),(7,12,15),(2,5,17),(3,6,11),(8,10,13),(0,1,9),(4,11,17),(3,6,16),(2,10,12),(5,14,15),(7,8,13)]
def cases():
    def cover(r,S):return tuple(tuple(j+1 for j,s in enumerate(S) if i in s) for i in range(r))
    yield 'original30','x3c',30,None,cover(18,S30)
    for n in (12,20,30,48,72,96):
        r=3*(n//5)
        for planted in (False,True):
            for i in range(4):
                rng=Random(3695100+100*n+10*int(planted)+i);S=[]
                if planted:
                    p=list(range(r));rng.shuffle(p);S=[tuple(p[j:j+3]) for j in range(0,r,3)]
                S += [tuple(rng.sample(range(r),3)) for _ in range(n-len(S))];rng.shuffle(S)
                yield f'x3c_{n}_{int(planted)}_{i}','x3c',n,planted,cover(r,S)
    rng=Random(3693302)
    for n in (12,20,32,48,72,96):
        for planted in (False,True):
            for i in range(8):
                w=tuple(rng.randrange(2) for _ in range(n));F=[]
                for _ in range(round(4.26*n)):
                    ids=rng.sample(range(n),3);c=tuple((j+1)*rng.choice((-1,1)) for j in ids)
                    if planted and not any(w[abs(l)-1]==int(l>0) for l in c):c=(-c[0],)+c[1:]
                    F.append(c)
                yield f'3sat_{n}_{int(planted)}_{i}','3sat',n,planted,tuple(F)
def valid(F,x,kind):
    return all((sum((x>>(abs(l)-1)&1)==int(l>0) for l in c)==1 if kind=='x3c' else any((x>>(abs(l)-1)&1)==int(l>0) for l in c)) for c in F)
def frontier(n,F,kind):
    t=time.perf_counter();pos=[0]*n;neg=[0]*n
    for j,c in enumerate(F):
        for l in c:(pos if l>0 else neg)[abs(l)-1]|=1<<j
    C=[a|b for a,b in zip(pos,neg)];left=set(range(n));past=0;order=[];width=0
    while left:
        ids=sorted(left);pre=[0];suf=[0]*(len(ids)+1)
        for i in ids:pre.append(pre[-1]|C[i])
        for k in range(len(ids)-1,-1,-1):suf[k]=suf[k+1]|C[ids[k]]
        d,i=min((((past|C[i])&(pre[k]|suf[k+1])).bit_count(),i) for k,i in enumerate(ids))
        order.append(i);past|=C[i];left.remove(i);width=max(width,d)
    suf=[0]*(n+1)
    for k in range(n-1,-1,-1):suf[k]=suf[k+1]|C[order[k]]
    prep=1000*(time.perf_counter()-t);t=time.perf_counter();stats=dict(width=width,order=order,states=1,peak=1,probes=0,layers=0,prep_ms=prep)
    def done(status,**kw):return dict(status=status,ms=1000*(time.perf_counter()-t),**stats,**kw)
    if any(not c for c in F):return done('EMPTY',count='0',witness=None)
    D={0:(1,0)}
    for k,i in enumerate(order):
        retiring=suf[k]&~suf[k+1];N={}
        for m,(count,w) in D.items():
            for b,hit in enumerate((neg[i],pos[i])):
                if stats['probes']>=CAP:return done('CENSORED',reason='probe_cap',partial_next=len(N))
                stats['probes']+=1
                if kind=='x3c' and m&hit:continue
                z=m|hit
                if z&retiring!=retiring:continue
                z&=suf[k+1];c,y=N.get(z,(0,w|(b<<i)));N[z]=(c+count,y)
        D=N;stats['layers']=k+1;stats['states']+=len(D);stats['peak']=max(stats['peak'],len(D))
        if not D:return done('EMPTY',count='0',witness=None)
    c,w=D[0];assert valid(F,w,kind)
    return done('WITNESS',count=str(c),witness=str(w))
def basis(A):
    B={}
    for a in A:
        while a:
            p=a.bit_length()-1
            if p in B:a^=B[p]
            else:B[p]=a;break
    return tuple(B.values())
def normal_width(n,F,kind,order):
    # Same rank objective/tie-break as original greedy normal tree;
    # rank-only measurement, not execution of the marked-mass solver.
    E={}
    if kind=='x3c':
        for c in F:
            a=sum(1<<(l-1) for l in c);b=1
            while a:
                p=a.bit_length()-1
                if p in E:u,v=E[p];a^=u;b^=v
                else:E[p]=(a,b);break
            if not a and b:return dict(status='PARITY_EMPTY',chart_dimension=None)
    free=[i for i in range(n) if i not in E];forms=[0]*n
    for j,i in enumerate(free):forms[i]=1<<j
    for p,(a,b) in sorted(E.items()):
        for i in range(p):
            if a>>i&1:forms[p]^=forms[i]
    A=[basis(forms[abs(l)-1] for l in c) for c in F];m=len(A);full=(1<<m)-1;B=basis(a for b in A for a in b);cache={0:(),full:B}
    def U(mask):
        if mask not in cache:
            v=mask;terms=[]
            while v:
                b=v&-v;terms.extend(A[b.bit_length()-1]);v^=b
            cache[mask]=basis(terms)
        return cache[mask]
    def width(mask):return len(U(mask))+len(U(full^mask))-len(B)
    ix={j:i for i,j in enumerate(order)};ids=sorted(range(m),key=lambda j:(min((ix[abs(l)-1] for l in F[j]),default=-1),j))
    def balanced(ids):
        if len(ids)<=1:
            mask=sum(1<<i for i in ids);return mask,width(mask)
        a,x=balanced(ids[:len(ids)//2]);b,y=balanced(ids[len(ids)//2:]);return a|b,max(x,y,width(a|b))
    _,fixed=balanced(ids);nodes=[1<<i for i in range(m)];w=max((width(k) for k in nodes),default=0);probes=0;required=m*(m-1)*(m+1)//6
    if required>TREE_CAP:return dict(status='TREE_PREFLIGHT',chart_dimension=len(free),fixed_width=fixed,greedy_width=None,required_candidates=required)
    while len(nodes)>1:
        d,_,mask,i,j=min((width(nodes[i]|nodes[j]),(nodes[i]|nodes[j]).bit_count(),nodes[i]|nodes[j],i,j) for i in range(len(nodes)) for j in range(i+1,len(nodes)))
        probes+=len(nodes)*(len(nodes)-1)//2;w=max(w,d);nodes.pop(j);nodes.pop(i);nodes.append(mask)
    assert probes==required
    return dict(status='MEASURED',chart_dimension=len(free),fixed_width=fixed,greedy_width=w,required_candidates=required)
class Z3:
    def __init__(self):
        self.z=C.CDLL(C.util.find_library('z3') or 'libz3.so.4');z=self.z
        z.Z3_mk_config.restype=C.c_void_p;z.Z3_mk_context.argtypes=[C.c_void_p];z.Z3_mk_context.restype=C.c_void_p
        z.Z3_del_config.argtypes=[C.c_void_p];z.Z3_del_context.argtypes=[C.c_void_p];z.Z3_eval_smtlib2_string.argtypes=[C.c_void_p,C.c_char_p];z.Z3_eval_smtlib2_string.restype=C.c_char_p
        z.Z3_get_full_version.restype=C.c_char_p;self.version=z.Z3_get_full_version().decode()
    def solve(self,n,F,kind):
        z=self.z;t=time.perf_counter();names=[f'x{i}' for i in range(n)]
        def lit(l):return names[l-1] if l>0 else f'(not {names[-l-1]})'
        P=[f'(set-option :timeout {TIMEOUT})']+[f'(declare-const {v} Bool)' for v in names]
        for c in F:
            P.append('(assert '+('(or '+' '.join(map(lit,c))+')' if c else 'false')+')')
            if kind=='x3c':P.extend(f'(assert (or (not {lit(a)}) (not {lit(b)})))' for j,a in enumerate(c) for b in c[j+1:])
        P.append('(check-sat)');script='\n'.join(P).encode();prep=1000*(time.perf_counter()-t);t=time.perf_counter();cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg)
        try:
            status=z.Z3_eval_smtlib2_string(ctx,script).decode().strip();assert status in ('sat','unsat','unknown'),status;witness=None
            if status=='sat':
                raw=z.Z3_eval_smtlib2_string(ctx,('(get-value ('+' '.join(names)+'))').encode()).decode();values=dict(re.findall(r'\(x(\d+) (true|false)\)',raw));assert len(values)==n,raw
                x=sum((v=='true')<<int(i) for i,v in values.items());assert valid(F,x,kind);witness=str(x)
            return dict(status=status,ms=1000*(time.perf_counter()-t),prep_ms=prep,witness=witness,version=self.version)
        finally:z.Z3_del_context(ctx)
def main():
    assert __debug__;path=Path(sys.argv[1]);source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest();Z=Z3();seen=set()
    if path.exists():
        for line in path.read_text().splitlines():
            r=json.loads(line);assert r['script_sha256']==source;seen.add(r['id'])
    with path.open('a',buffering=1) as f:
        for name,kind,n,planted,F in cases():
            if name in seen:continue
            q=frontier(n,F,kind);z=Z.solve(n,F,kind);w=normal_width(n,F,kind,q['order'])
            if q['status']!='CENSORED' and z['status']!='unknown':assert (q['status']=='WITNESS')==(z['status']=='sat'),name
            if planted:assert q['status']!='EMPTY' and z['status']!='unsat',name
            if w['status']=='PARITY_EMPTY':assert z['status']!='sat' and q['status']!='WITNESS'
            if n<=12:
                c=sum(valid(F,x,kind) for x in range(1<<n));assert q['status']!='CENSORED' and int(q['count'])==c
                assert z['status']=='unknown' or (z['status']=='sat')==bool(c)
            r=dict(id=name,family=kind,n=n,m=len(F),planted=planted,source_sha256=hashlib.sha256(json.dumps(F,separators=(',',':')).encode()).hexdigest(),script_sha256=source,frontier=q,normal=w,z3=z)
            f.write(json.dumps(r,separators=(',',':'))+'\n')
    R=[json.loads(l) for l in path.read_text().splitlines()]
    for k in sorted({(r['family'],r['n']) for r in R if r['id']!='original30'}):
        a=[r for r in R if (r['family'],r['n'])==k and r['id']!='original30'];b=[r['normal'] for r in a if r['normal']['status']!='PARITY_EMPTY'];g=[v['greedy_width'] for v in b if v['greedy_width'] is not None]
        print(k,len(a),'width',median(r['frontier']['width'] for r in a),'peak',median(r['frontier']['peak'] for r in a),'completed',sum(r['frontier']['status']!='CENSORED' for r in a),'z3',sum(r['z3']['status']!='unknown' for r in a),'fixed',median(v['fixed_width'] for v in b) if b else None,'greedy',median(g) if g else None,'greedy_n',len(g),'parity_empty',len(a)-len(b),flush=True)
    print('cases',len(R),'Z3',Z.version,'sha256',source)
if __name__=='__main__':main()
