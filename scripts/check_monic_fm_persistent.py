"""Persistent chain-ring row acquisition for the original FM receiver.
DASHI Paper 11 / #1548: retain the solved fibre and original row charges.
Classical modular elimination, no polynomial-time or syntomic claim.
"""
from ast import literal_eval
from itertools import product
from random import Random
from time import perf_counter
import json


def tidy(a,m): return {k:v%m for k,v in a.items() if v%m}
def axpy(a,b,s,m):
    r=a.copy()
    for k,v in b.items():
        t=(r.get(k,0)+s*v)%m
        if t:r[k]=t
        else:r.pop(k,None)
    return r

def dot(a,b,m): return sum(v*b.get(k,0) for k,v in a.items())%m


class PersistentFibre:
    """Triangular Howell-style equations over Z/p^N, including annihilators.
    Each pivot and inconsistency carries its combination of original rows.
    New constraints restrict the retained fibre; old rows are not re-eliminated.
    """
    def __init__(self,m,p=5):
        t=m
        if p<2 or m<p:raise ValueError('invalid modulus')
        while t%p==0:t//=p
        if t!=1:raise ValueError('not a prime-power modulus')
        self.m=m;self.p=p;self.original=[];self.pivots={};self.conflict=None
        self.ops=0;self.steps=0
    def lead(self,a):return min(a,key=repr)
    def valpower(self,c):
        v=1
        while c%(v*self.p)==0:v*=self.p
        return v
    def scale(self,row,k):
        a,b,t=row;m=self.m
        return tidy({j:k*v for j,v in a.items()},m),k*b%m,tidy({j:k*v for j,v in t.items()},m)
    def subtract(self,row,r,k):
        a,b,t=row;A,B,T=r;m=self.m;self.ops+=len(A)+len(T)
        return axpy(a,A,-k,m),(b-k*B)%m,axpy(t,T,-k,m)
    def insert(self,a,b,cap=None):
        old=self.pivots.copy();n=len(self.original)
        try:return self._insert(a,b,cap)
        except OverflowError:
            self.pivots=old;del self.original[n:];self.conflict=None;raise
    def terms(self):return sum(len(a)+len(t) for a,b,t in self.pivots.values())
    def _insert(self,a,b,cap):
        if self.conflict is not None:raise ValueError('already inconsistent')
        m=self.m;a=tidy(a,m);b%=m;i=len(self.original);self.original.append((a,b))
        queue=[(a,b,{i:1})]
        while queue:
            if cap is not None and self.terms()+sum(len(a)+len(t) for a,b,t in queue)>cap:raise OverflowError("persistent pivot fill cap")
            row=queue.pop();self.steps+=1
            while row[0]:
                j=self.lead(row[0]);c=row[0][j];v=self.valpower(c)
                old=self.pivots.get(j)
                if old is not None and old[0][j]<=v:
                    row=self.subtract(row,old,c//old[0][j]);continue
                row=self.scale(row,pow(c//v,-1,m));assert row[0][j]==v
                self.pivots[j]=row
                if cap is not None and self.terms()>cap:raise OverflowError("persistent pivot fill cap")
                # A nonunit pivot forces its tail annihilator; retaining this
                # is essential for later extensions and integral carries.
                if v>1:queue.append(self.scale(row,m//v))
                if old is not None:queue.append(self.subtract(old,row,old[0][j]//v))
                break
            else:
                if row[1]:self.conflict=row;return False
        return True
    def witness(self):
        if self.conflict is not None:return None
        x={};m=self.m
        for j in sorted(self.pivots,key=repr,reverse=True):
            a,b,_=self.pivots[j];v=a[j];r=(b-dot(a,x,m))%m
            assert r%v==0
            if r:x[j]=r//v
        assert all(dot(a,x,m)==b for a,b in self.original)
        return x
    def verify(self):
        m=self.m
        for a,b,t in list(self.pivots.values())+([self.conflict] if self.conflict else []):
            A={};B=0
            for i,c in t.items():
                u,v=self.original[i];A=axpy(A,u,c,m);B=(B+c*v)%m
            assert A==a and B==b
        if self.conflict:
            assert not self.conflict[0] and self.conflict[1];return
        def reduce(row):
            a,b,t=row
            while a:
                j=self.lead(a);r=self.pivots.get(j)
                if r is None or a[j]%r[0][j]:raise ValueError('incomplete checkpoint')
                a,b,t=self.subtract((a,b,t),r,a[j]//r[0][j])
            assert b==0
        for j,r in self.pivots.items():
            assert self.lead(r[0])==j and self.valpower(r[0][j])==r[0][j]
            reduce(self.scale(r,m//r[0][j]))
        for a,b in self.original:reduce((a,b,{}))
    def save(self,path,identity,labels=(),pending=()):
        def pack(a):return [[repr(k),v] for k,v in a.items()]
        def row(r):return [pack(r[0]),r[1],pack(r[2])]
        payload=dict(identity=identity,labels=list(map(repr,labels)),pending=list(map(repr,pending)),m=self.m,p=self.p,original=[[pack(a),b] for a,b in self.original],
                     pivots=[[repr(k),row(v)] for k,v in self.pivots.items()],conflict=row(self.conflict) if self.conflict else None)
        from pathlib import Path
        path=Path(path);tmp=path.with_suffix(path.suffix+'.tmp');tmp.write_text(json.dumps(payload));tmp.replace(path)
    @classmethod
    def load(cls,path,identity):
        from pathlib import Path
        x=json.loads(Path(path).read_text());assert x['identity']==identity
        def unpack(a):return {literal_eval(k):v for k,v in a}
        def row(r):return unpack(r[0]),r[1],unpack(r[2])
        F=cls(x['m'],x['p']);F.original=[(unpack(a),b) for a,b in x['original']]
        F.pivots={literal_eval(k):row(v) for k,v in x['pivots']};F.conflict=row(x['conflict']) if x['conflict'] else None
        F.labels=list(map(literal_eval,x["labels"]));F.pending=list(map(literal_eval,x["pending"]))
        F.verify();return F


def acquire(column,row,rhs,mod,h,*,max_rows=64,max_rounds=12,max_nnz=100000,
            seed_rows=1,batch=4,checkpoint=None,identity=None,coordinate_map=None,packet_metrics=False,direct_packet_row=None,restore_coordinates=None):
    """Same original mixed FM receiver. Incremental fibre + original row charge.
    For resume, identity must bind chart, coefficients, mark and operator code.
    A checkpoint is not an acceptance certificate: both outcomes replay.
    """
    if coordinate_map is not None:
        from check_monic_fm_packet_persistent import acquire_packets
        return acquire_packets(acquire,column,row,rhs,mod,h,coordinate_map,
                               max_rows=max_rows,max_rounds=max_rounds,max_nnz=max_nnz,
                               seed_rows=seed_rows,batch=batch,checkpoint=checkpoint,identity=identity,
                               direct_packet_row=direct_packet_row)
    if direct_packet_row is not None:raise ValueError('direct packet row requires coordinates')
    from pathlib import Path
    rhs=tidy(rhs,mod)
    if not h or mod%h or any(v%(mod//h) for v in rhs.values()):raise ValueError('invalid marked RHS')
    F=PersistentFibre(mod);labels=[];pending=list(rhs)[:seed_rows];cached={};history=[]
    if checkpoint is not None:
        if not identity:raise ValueError('checkpoint requires original producer identity')
        if Path(checkpoint).exists():
            F=PersistentFibre.load(checkpoint,[identity,mod,h,repr(sorted(rhs.items(),key=repr))])
            labels=F.labels;pending=F.pending
            if len(labels)!=len(F.original) or len(set(labels))!=len(labels):raise ValueError('invalid checkpoint labels')
            if any(b!=rhs.get(r,0) for r,(_,b) in zip(labels,F.original)):raise ValueError('stale RHS')
            if restore_coordinates is not None:restore_coordinates(F.original)
    def save():
        if checkpoint is not None:F.save(checkpoint,[identity,mod,h,repr(sorted(rhs.items(),key=repr))],labels,pending)
    def report(status,**extra):
        if packet_metrics:
            def profile(rows):
                counts=dict(moment_terms=0,residual_terms=0,raw_terms=0,
                            moment_only_rows=0,residual_rows=0,raw_rows=0)
                for a in rows:
                    kinds=set()
                    for k in a:
                        kind=('moment' if k[0]=='packet' and k[2].startswith('M') else
                              'residual' if k[0]=='packet' else 'raw')
                        counts[kind+'_terms']+=1;kinds.add(kind)
                    if kinds=={'moment'}:counts['moment_only_rows']+=1
                    if 'residual' in kinds:counts['residual_rows']+=1
                    if 'raw' in kinds:counts['raw_rows']+=1
                return counts
            extra['packet_profile']={'original':profile(a for a,b in F.original),
                                     'pivots':profile(a for a,b,t in F.pivots.values())}
        save();return dict(status=status,rounds=history,rows=len(labels),columns=len(cached),
                           pivot_terms=F.terms(),elimination_ops=F.ops,**extra)
    for turn in range(max_rounds):
        try:
            for r in [r for r in pending if r not in labels][:max(batch,seed_rows)]:
                if F.conflict:break
                if len(labels)>=max_rows:raise OverflowError('row cap')
                a=tidy(row(r),mod)
                if sum(len(a) for a,_ in F.original)+len(a)>max_nnz:raise OverflowError('incidence cap')
                F.insert(a,rhs.get(r,0),cap=max_nnz);labels.append(r)
            w=F.witness()
            hist=dict(rows=len(labels),incidences=sum(len(a) for a,b in F.original),pivot_terms=F.terms())
            history.append(hist)
            if w is None:
                cert={labels[i]:v for i,v in F.conflict[2].items()}
                # Repull the complete incidence of every charged original row.
                # This validates a resumed checkpoint as well as a fresh proof.
                total={};cols=set()
                for r,v in cert.items():
                    a=tidy(row(r),mod);cols.update(a);total=axpy(total,a,v,mod)
                if total or not dot(rhs,cert,mod):raise ArithmeticError('separator reverse replay failed')
                for k in cols:
                    if k not in cached:cached[k]=tidy(column(*k),mod)
                    if dot(cached[k],cert,mod):raise ArithmeticError('separator forward replay failed')
                return report('NONMEMBER',certificate=cert,mark_pair=dot(rhs,cert,mod))
            residual=rhs.copy()
            for k,v in w.items():
                if k not in cached:cached[k]=tidy(column(*k),mod)
                residual=axpy(residual,cached[k],-v,mod)
            if any(r in labels for r in residual):raise ArithmeticError('retained row replay failed')
            hist.update(witness_terms=len(w),residual_rows=len(residual))
            if not residual:return report('MEMBER',witness=w)
            pending=sorted(residual,key=lambda r:(r not in rhs,repr(r)))
            save()
        except OverflowError as e:return report('UNKNOWN_RESOURCE',reason=str(e),pending=pending)
    return report('UNKNOWN_RESOURCE',reason='round cap',pending=pending)


def check():
    rng=Random(369);checks=0
    for p in (2,3,5):
        for N in (1,2,3):
            m=p**N
            for _ in range(30):
                F=PersistentFibre(m,p);E=[]
                for step in range(5):
                    a={j:rng.randrange(m) for j in range(2)};b=rng.randrange(m);E.append((a,b))
                    ok=F.insert(a,b);got=F.witness();F.verify()
                    expect=any(all(dot(a,dict(enumerate(x)),m)==b for a,b in E) for x in product(range(m),repeat=2))
                    assert ok==expect==(got is not None);checks+=1
                    if not ok:break
    from tempfile import TemporaryDirectory
    from pathlib import Path
    with TemporaryDirectory() as d:
        F=PersistentFibre(125);F.insert({('x',0):25,('u',1):5},0)
        p=Path(d)/'fibre.json';F.save(p,'original-chart');G=PersistentFibre.load(p,'original-chart')
        assert G.witness()==F.witness();assert not G.insert({('u',1):5},1);G.verify();checks+=2
    # Original receiver contract, including resume and a genuine contradiction.
    with TemporaryDirectory() as d:
        C={('x',0):{0:25,1:25}};R={i:{k:v[i] for k,v in C.items() if i in v} for i in (0,1)}
        for b,status in [(25,'MEMBER'),(50,'NONMEMBER')]:
            path=Path(d)/str(b);rhs={0:25,1:b}
            first=acquire(lambda o,k:C[o,k],lambda r:R[r],rhs,125,5,max_rounds=1,checkpoint=path,identity='fixture')
            second=acquire(lambda o,k:C[o,k],lambda r:R[r],rhs,125,5,max_rounds=4,checkpoint=path,identity='fixture')
            assert second['status']==status;checks+=1
            if status=='NONMEMBER':assert first['status']=='UNKNOWN_RESOURCE';checks+=1
    # Same consistent rows, compare incremental operations to repeated rebuild.
    n=80;rows=[];w={j:rng.randrange(125) for j in range(n)}
    for i in range(n):
        a={i:5 if i%3==0 else 1,(i+1)%n:5,(i+7)%n:1};rows.append((a,dot(a,w,125)))
    F=PersistentFibre(125);t=perf_counter()
    for a,b in rows:assert F.insert(a,b);F.witness()
    dt=perf_counter()-t;inc=F.ops;F.verify();rebuild=0;t=perf_counter()
    for i in range(1,n+1):
        G=PersistentFibre(125)
        for a,b in rows[:i]:assert G.insert(a,b)
        G.witness();rebuild+=G.ops
    print('PASS',checks,'brute prefix and checkpoint controls; incremental',inc,'rebuild',rebuild,'seconds',round(dt,4),round(perf_counter()-t,4))

if __name__=='__main__':check()
