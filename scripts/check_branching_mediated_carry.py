#!/usr/bin/env python3
"""Shared-ID DAG specialization of selected T19 -> T3 mediation.
Pull back linear demands; retain original gate-row certificates and free source IDs.
No external admission or general nonlinear gluing inferred.
"""
from itertools import product
import numpy as np
from check_mediated_carry_fibre import solve, selected, edges


def add(dst, src, a=1):
    for k,v in src.items():
        w=(dst.get(k,0)+a*v)%3
        if w: dst[k]=w
        else: dst.pop(k,None)
    return dst


def evaluate(row, values):
    return sum(v*values[k] for k,v in row.items())%3


class Fabric:
    def __init__(self):
        self.sources={};self.cells={};self.gates={};self.rows={}

    def source(self,name):
        k=('source',name);self.sources[k]=None;return k

    def cell(self,name,keys=None):
        assert name not in self.cells
        keys=tuple(self.source((name,i)) for i in range(3)) if keys is None else tuple(keys)
        assert len(keys)==3 and all(k in self.sources for k in keys)
        self.cells[name]=keys;return name

    def carry(self,name,ports,face=None):
        assert name not in self.cells and len(ports)==6 and all(p in self.cells for p in ports)
        face=self.source((name,'face')) if face is None else face
        assert face in self.sources
        out=tuple(('output',name,i) for i in range(3));self.cells[name]=out
        self.gates[name]=(tuple(ports),face)
        for i,k in enumerate(out):
            row={k:1}
            if i==2:add(row,{face:1},-1)
            else:
                for p in ports[:3]:add(row,{self.cells[p][i]:1},-1)
            self.rows[k]=row
        return name

    def forward(self,src):
        assert set(src)==set(self.sources) and all(v in (0,1,2) for v in src.values())
        v=dict(src)
        for name,(ports,f) in self.gates.items():
            local=np.array([v[k] for p in ports for k in self.cells[p]]+[v[f]],dtype=np.int64)
            y=selected(edges(local))
            v.update(zip(self.cells[name],map(int,y)))
        assert all(evaluate(row,v)==0 for row in self.rows.values())
        return v

    def pull(self,demand):
        # demand = source row + sum(trace[k] * original gate row k)
        p={};add(p,demand);trace={}
        assert set(p)<=self.sources.keys()|self.rows.keys()
        for k,row in reversed(self.rows.items()):
            a=p.get(k,0)
            if a:trace[k]=a;add(p,row,-a)
        assert set(p)<=self.sources.keys()
        rebuilt=dict(p)
        for k,a in trace.items():add(rebuilt,self.rows[k],a)
        clean={};add(clean,demand);assert rebuilt==clean
        return p,trace

    def acquire(self,demands):
        pulls=[self.pull(row) for row,b in demands]
        keys=tuple(k for k in self.sources if any(k in p for p,t in pulls))
        active=set(keys);rest=tuple(k for k in self.sources if k not in active)
        A=np.array([[p.get(k,0) for k in keys] for p,t in pulls],dtype=np.int64).reshape(len(demands),len(keys))
        b=np.array([b%3 for row,b in demands],dtype=np.int64)
        if not len(keys):
            bad=np.flatnonzero(b);lam=None
            if len(bad):lam=np.eye(len(b),dtype=np.int64)[bad[0]]
            result=(np.zeros(0,dtype=np.int64),np.zeros((0,0),dtype=np.int64)) if lam is None else None
        else:result,lam=solve(A,b,len(keys))
        if result is None:
            dual={};check={}
            for i,(row,_) in enumerate(demands):
                a=int(lam[i]);add(check,row,a)
                add(dual,pulls[i][1],-a)
            for k,a in dual.items():add(check,self.rows[k],a)
            assert not check and int(lam@b)%3
            return None,(tuple(map(int,lam)),dual)
        z,B=result
        # Each nullspace row has its last nonzero at its own free column.
        free=tuple(keys[int(np.flatnonzero(r)[-1])] for r in B)
        assert np.array_equal(B[:,[keys.index(k) for k in free]],np.eye(len(free),dtype=np.int64))
        return Packet(self,demands,keys,rest,z,B,free),None


class Packet:
    def __init__(self,fabric,demands,keys,rest,z,B,free):
        self.fabric=fabric;self.demands=demands;self.keys=keys;self.rest=rest
        self.z=z;self.B=B;self.free=free;self.residual=free+rest
        self.rank=len(keys)-len(B);self.mass=3**len(self.residual)

    def reopen(self,residual):
        assert set(residual)==set(self.residual)
        t=np.array([residual[k] for k in self.free],dtype=np.int64)
        src=dict(zip(self.keys,map(int,(self.z+t@self.B)%3)))
        src.update((k,residual[k]) for k in self.rest)
        assert all(src[k]==residual[k] for k in self.residual)
        v=self.fabric.forward(src)
        assert all(evaluate(row,v)==b%3 for row,b in self.demands)
        return src,v

    def retain(self,src):
        v=self.fabric.forward(src)
        assert all(evaluate(row,v)==b%3 for row,b in self.demands)
        return {k:src[k] for k in self.residual}


def original_oracle(f,demands):
    keys=tuple(f.sources)+tuple(f.rows)
    rows=list(f.rows.values())+[r for r,b in demands]
    A=np.array([[r.get(k,0) for k in keys] for r in rows],dtype=np.int64)
    b=np.array([0]*len(f.rows)+[b for r,b in demands],dtype=np.int64)%3
    result,dual=solve(A,b,len(keys))
    return 0 if result is None else 3**len(result[1])


def output_demands(f,n,y):return [({k:1},int(v)) for k,v in zip(f.cells[n],y)]


def branch(f,n,root):
    return f.carry(n,(root,)+tuple(f.cell((n,i)) for i in range(5)))


def join(f,n,parents):
    return f.carry(n,tuple(parents)+tuple(f.cell((n,i)) for i in range(3)))


def main():
    rng=np.random.default_rng(369);cases=states=positive=negative=reopens=0
    for trial in range(100):
        f=Fabric();keys=[f.source(i) for i in range(4)]
        names=[f.cell(i,[keys[j] for j in rng.integers(0,4,3)]) for i in range(3)]
        for i in range(3,7):
            ports=[names[j] for j in rng.integers(0,len(names),6)]
            names.append(f.carry(i,ports,keys[int(rng.integers(0,4))]))
        reads=list(f.sources)+list(f.rows)
        src=dict(zip(keys,map(int,rng.integers(0,3,4))));v=f.forward(src)
        ds=[({reads[j]:1},v[reads[j]]) for j in rng.integers(0,len(reads),3)]
        if trial%2:ds.append((dict(ds[0][0]),(ds[0][1]+1)%3))
        ref=[]
        for x in product(range(3),repeat=4):
            s=dict(zip(keys,x));q=f.forward(s)
            if all(evaluate(r,q)==b for r,b in ds):ref.append(s)
        p,why=f.acquire(ds);mass=0 if p is None else p.mass
        assert mass==len(ref)==original_oracle(f,ds)
        if p:
            positive+=1
            for s in ref:assert p.reopen(p.retain(s))[0]==s;reopens+=1
        else:negative+=1;assert why is not None
        cases+=1;states+=3**4
    print('PASS',cases,'shared-ID DAGs;',states,'exhaustive assignments;',positive,'positive;',negative,'negative;',reopens,'exact source reopens')
    # Shared root used twice, then three times. In the three-way join,
    # its x/y contributions cancel, but the root remains a source ID.
    f=Fabric();root=f.cell('root');a=branch(f,'a',root);b=branch(f,'b',root);c=branch(f,'c',root)
    extra=f.cell('extra');two=join(f,'two',(a,b,extra));three=join(f,'three',(a,b,c))
    for i in (0,1):
        k=f.cells[root][i];assert f.pull({f.cells[two][i]:1})[0][k]==2
        assert k not in f.pull({f.cells[three][i]:1})[0]
    # Condition every other input to zero. Shared-root cancellation is
    # pointwise, unlike cancellation of the mean of independent copies.
    hist=[0,0,0];wrong=[0,0,0]
    for x in product(range(3),repeat=3):
        src=dict.fromkeys(f.sources,0);src.update(zip(f.cells[root],x))
        v=f.forward(src);hist[v[f.cells[three][0]]]+=1
        wrong[sum(x)%3]+=1  # three independently copied scalar roots
    assert hist==[27,0,0] and wrong==[9,9,9]
    assert len(f.sources)==74
    for y in product(range(3),repeat=3):
        ds=output_demands(f,three,y);p,_=f.acquire(ds);assert p.rank==3 and p.mass==3**71
        assert p.mass==original_oracle(f,ds)
        s,v=p.reopen({k:int(rng.integers(0,3)) for k in p.residual})
        assert p.reopen(p.retain(s))[0]==s
    # No duplicated-row trick: target of a gate contradicted by its
    # three independently demanded participant x values.
    ds=[({f.cells[three][0]:1},1)]+[({f.cells[n][0]:1},0) for n in (a,b,c)]
    p,why=f.acquire(ds);assert p is None and why[1] and original_oracle(f,ds)==0
    print('PASS diamond / three-way shared root; 27 fibres; original gate-row contradiction')
    # 100 nested three-way branches; root coordinates at earlier depths
    # cancel from final observer, but are retained exactly once.
    f=Fabric();root=f.cell('root');end=root
    for d in range(100):
        parents=[branch(f,(d,j),end) for j in range(3)]
        end=join(f,(d,'join'),parents)
    assert len(f.sources)==5803 and len(f.gates)==400
    ds=output_demands(f,end,(1,2,0));p,_=f.acquire(ds)
    assert p.rank==3 and len(p.residual)==5800 and len(p.keys)==13
    s,v=p.reopen({k:int(rng.integers(0,3)) for k in p.residual})
    assert p.reopen(p.retain(s))[0]==s
    print('PASS 100-depth / 400-gate DAG;',len(f.sources),'unique source trits;',len(p.keys),'demand-active trits;',len(p.residual),'residual trits')
    # Demand the previously invisible root: no guessing or reacquisition
    # of duplicated histories; same source IDs, rank increases by 3.
    p2,_=f.acquire(ds+output_demands(f,root,(0,1,2)))
    assert p2.rank==6 and p2.mass==3**5797
    p2.reopen({k:0 for k in p2.residual})
    print('PASS actual root reopening; rank 3 -> 6')


if __name__=='__main__':main()
