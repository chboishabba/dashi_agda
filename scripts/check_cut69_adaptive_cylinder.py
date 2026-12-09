#!/usr/bin/env python3
"""Public cylinder portfolio: choose per pair before coefficient contraction.
The multiplication budget includes acquired kernels and paid numeric planning.
Conservative cardinality bounds can refuse otherwise affordable workloads.
"""
from itertools import product
from random import Random
import check_cut68_shared_cylinder as C


def trie(queries,d):
    nodes={():set()}; requested=set(queries)
    for p in requested:
        assert len(p)<=d and all(x in (0,1,2) for x in p)
        for k,x in enumerate(p):
            nodes.setdefault(p[:k],set()).add(x)
            nodes.setdefault(p[:k+1],set())
    return nodes,requested


def bounds(pair,nodes,requested,m):
    _,free,fixed=pair; d=len(free)
    # Multiplication/addition calls on small cardinality counters are paid.
    # Nonzero scans and comparisons are separate metadata work.
    f=[sum(bool(w) for _,_,w in row) for row in free]
    g=[[sum(bool(w) for _,_,w in row) for row in axis] for axis in fixed]
    scans=sum(map(len,free))+sum(len(row) for axis in fixed for row in axis); visits=0
    axiswidth=[m.plus(m.times(3,i),1) for i in range(d+1)]
    width=[m.times(w,w) for w in axiswidth]
    sp=[1]*(d+1); sw=[0]*(d+1); fn=[0]*(d+1); sf=[1]*(d+1)
    shared=0
    for i in range(d-1,-1,-1):
        sp[i]=m.times(f[i],sp[i+1])
        sw[i]=m.times(f[i],m.plus(1,sw[i+1]))
        fn[i]=m.plus(f[i],fn[i+1])
        e=m.times(f[i],sf[i+1]); shared=m.plus(shared,e)
        sf[i]=min(e,m.plus(m.times(3,d-i),1))
    independent=0
    def walk(p,c,work):
        nonlocal independent,shared,visits
        visits+=1; k=len(p)
        if p in requested:
            tail=min(m.times(c,sw[k]),m.times(width[d],fn[k]))
            end=min(m.times(c,sp[k]),width[d])
            independent=m.plus(independent,m.plus(m.plus(work,tail),m.plus(m.times(2,end),1)))
            shared=m.plus(shared,m.plus(m.times(c,m.plus(m.times(2,sf[k]),1)),1))
        for x in nodes[p]:
            e=m.times(c,g[k][x]); shared=m.plus(shared,e)
            walk(p+(x,),min(e,width[k+1]),m.plus(work,e))
    walk((),1,0)
    return independent,shared,scans,visits


def independent(pair,powers,requested,m):
    scale,free,fixed=pair; out={}
    for p in requested:
        a={(0,0):1}
        for i,row in enumerate(free):
            a=C.extend(a,fixed[i][p[i]] if i<len(p) else row,m)
        out[p]=m.times(scale,C.read(a,powers,m))
    return out


def shared(pair,powers,nodes,requested,m):
    scale,free,fixed=pair; d=len(free); out={}
    suffix=[None]*(d+1); suffix[d]={(0,0):1}
    for i in range(d-1,-1,-1): suffix[i]=C.extend(suffix[i+1],free[i],m)
    def walk(p,a):
        if p in requested:
            mass=0
            for (s,q),z in a.items():
                response=0
                for (j,k),v in suffix[len(p)].items():
                    response=m.plus(response,m.times(m.times(v,powers[s+j]),powers[q+k]))
                mass=m.plus(mass,m.times(z,response))
            out[p]=m.times(scale,mass)
        for x in nodes[p]: walk(p+(x,),C.extend(a,fixed[len(p)][x],m))
    walk((),{(0,0):1})
    return out


def adaptive(terms,t,queries,budget=None):
    d=len(terms[0]); nodes,requested=trie(queries,d)
    acq=C.Meter(); powers,pairs=C.kernels(terms,t,acq)
    plan=C.Meter(); choices=[]; scans=visits=0
    for pair in pairs:
        a,b,s,v=bounds(pair,nodes,requested,plan)
        choices.append((a,b)); scans+=s; visits+=v
    # Sum/selection operations on cost counters are also paid.
    cap=0
    for a,b in choices: cap=plan.plus(cap,min(a,b))
    # This is a cap on admitted multiplication occurrences, not total CPU work.
    paid_cap=acq.mul+plan.mul+cap
    receipt=dict(acq=acq.mul,plan=plan.mul,plan_add=plan.add,cap=paid_cap,
                 scans=scans,visits=visits,shared=sum(b<a for a,b in choices),pairs=len(pairs))
    if budget is not None and paid_cap>budget: return None,receipt
    run=C.Meter(); result={p:0 for p in requested}
    for pair,(a,b) in zip(pairs,choices):
        before=run.mul
        out=shared(pair,powers,nodes,requested,run) if b<a else independent(pair,powers,requested,run)
        assert run.mul-before<=min(a,b)
        for p,x in out.items(): result[p]=run.plus(result[p],x)
    receipt.update(run=run.mul,total=acq.mul+plan.mul+run.mul,
                   adds=acq.add+plan.add+run.add)
    assert receipt['total']<=paid_cap
    return [result[p] for p in queries],receipt


def sparse_kernels(terms,t,nodes,m):
    d=len(terms[0]); used=[set() for _ in range(d)]
    for p,children in nodes.items():
        if len(p)<d: used[len(p)].update(children)
    h=[]; fixed_terms=[]
    for term in terms:
        assert len(term)==d
        rows=[]; fixed=[]
        for i,(a,b,c) in enumerate(term):
            q=m.plus(a,c)
            u=(m.plus(q,b),m.plus(a,-c),m.plus(q,-m.times(2,b)))
            rows.append(u); digits=[[] for _ in range(3)]
            for x in used[i]:
                digits[x]=[(C.LAM[j],m.times(C.W[j]*C.V[j][x],u[j]))
                           for j in range(3) if C.V[j][x] and u[j]]
            fixed.append(digits)
        h.append(rows); fixed_terms.append(fixed)
    powers=[C.power(3-s,t,m) for s in range(3*d+1)]
    pairs=[]
    for a in range(len(h)):
        for b in range(a,len(h)):
            free=[]; fixed=[]
            for i,(u,v) in enumerate(zip(h[a],h[b])):
                free.append([(C.LAM[j],C.LAM[j],m.times(6*C.W[j],m.times(u[j],v[j])))
                             for j in range(3) if u[j] and v[j]])
                fixed.append([[(j,k,m.times(z,w)) for j,z in fixed_terms[a][i][x]
                               for k,w in fixed_terms[b][i][x]] for x in range(3)])
            pairs.append((1 if a==b else 2,free,fixed))
    return powers,pairs


def cheap(terms,t,queries,route=None):
    d=len(terms[0]); nodes,req=trie(queries,d)
    m=C.Meter(); powers,pairs=sparse_kernels(terms,t,nodes,m); acquisition=m.mul
    # Metadata-only heuristic; no evaluation of either numeric alternative.
    # This is not a certificate of minimum arithmetic cost.
    if route is None:
        route='shared' if d>=3 and len(req)>1 and sum(map(len,req))>len(nodes)-1 else 'independent'
    out={p:0 for p in req}
    for pair in pairs:
        values=(shared(pair,powers,nodes,req,m) if route=='shared'
                else independent(pair,powers,req,m))
        for p,v in values.items(): out[p]=m.plus(out[p],v)
    return [out[p] for p in queries],m,acquisition,route


def main():
    rng=Random(69); checks=bound_checks=0; cases=0; wins=0; cheap_wins=0; cheap_matches=0
    for d in (2,3,4,6,9):
        terms=C.original_terms(d) if d>=3 else [[tuple(rng.randrange(-2,3) for _ in range(3)) for _ in range(d)] for _ in range(3)]
        if d<=4: batch=[p for k in range(d+1) for p in product(range(3),repeat=k)]
        else:
            paths=[tuple(rng.randrange(3) for _ in range(d)) for _ in range(4)]
            batch=sorted({()}|{p[:k]+(x,) for p in paths for k in range(d) for x in range(3)})
        for t in (0,3):
            for queries in ([()],batch):
                got,r=adaptive(terms,t,queries)
                a,ma=C.stateless(terms,t,queries); b,mb,_,_=C.shared(terms,t,queries)
                assert got==a==b; checks+=2*len(queries)
                # Test both bounds independently, not as a deployed selector.
                nodes,req=trie(queries,d); powers,pairs=C.kernels(terms,t,C.Meter())
                for pair in pairs:
                    ca,cb,_,_=bounds(pair,nodes,req,C.Meter())
                    mm=C.Meter(); x=independent(pair,powers,req,mm); assert mm.mul<=ca
                    mm=C.Meter(); y=shared(pair,powers,nodes,req,mm); assert mm.mul<=cb
                    assert x==y; bound_checks+=3
                assert adaptive(terms,t,queries,r['cap']-1)[0] is None
                assert adaptive(terms,t,queries,r['cap'])[0]==got
                c,mc,ac,route=cheap(terms,t,queries)
                ca,mi,ai,_=cheap(terms,t,queries,'independent')
                cb,ms,ass,_=cheap(terms,t,queries,'shared')
                assert c==ca==cb==got and ac==ai==ass
                cheap_wins+=mc.mul<min(ma.mul,mb.mul)
                cheap_matches+=mc.mul==min(mi.mul,ms.mul)
                checks+=3*len(queries)
                cases+=1; wins+=r['total']<min(ma.mul,mb.mul)
                print(f'SPARSE {route}: acquisition={ac} total={mc.mul} same-acq independent/shared={mi.mul}/{ms.mul}; adds={mc.add}')
                print(f'd={d} t={t} q={len(queries)} chosen shared={r["shared"]}/{r["pairs"]} paid={r["total"]} plan={r["plan"]} cap={r["cap"]} independent={ma.mul} shared={mb.mul} plan_add={r["plan_add"]} scans={r["scans"]} visits={r["visits"]}')
    # Dense independent check for a mixed-sign nonseparable supplied sum.
    d=4; terms=[[tuple(rng.randrange(-2,3) for _ in range(3)) for _ in range(d)] for _ in range(3)]
    queries=[p for k in range(d+1) for p in product(range(3),repeat=k)]
    got,r=adaptive(terms,3,queries); dense=C.dense(terms,d,3)
    assert all(v==6**(2*d)*sum(x*x for q,x in dense.items() if q[:len(p)]==p) for p,v in zip(queries,got)); checks+=len(queries)
    assert adaptive([[(1,1,1)],[(-1,-1,-1)]],2,[(),(0,),(1,),(2,)])[0]==[0]*4
    # Held-out query shapes, including duplicates, random factors, and cancellation.
    # Compare the rule against both routes with the same sparse acquisition.
    hold=Random(690); hold_matches=hold_checks=0
    for i in range(18):
        d=2+i%4
        terms=[[tuple(hold.randrange(-2,3) for _ in range(3)) for _ in range(d)] for _ in range(1+i%3)]
        queries=[tuple(hold.randrange(3) for _ in range(hold.randrange(d+1))) for _ in range(2+i)]
        got,mg,_,_=cheap(terms,3,queries)
        a,ma,_,_=cheap(terms,3,queries,'independent')
        b,mb,_,_=cheap(terms,3,queries,'shared')
        dense=C.dense(terms,d,3)
        assert got==a==b and all(v==6**(2*d)*sum(x*x for q,x in dense.items() if q[:len(p)]==p) for p,v in zip(queries,got))
        hold_checks+=3*len(queries)
        hold_matches+=mg.mul==min(ma.mul,mb.mul)
    assert cheap([[(1,1,1)],[(-1,-1,-1)]],2,[(),(0,),(1,),(2,)])[0]==[0]*4
    print(f'HELD-OUT {hold_checks} exact comparisons; heuristic matches cheaper sparse route {hold_matches}/18')
    print(f'SPARSE wins vs Cut68 {cheap_wins}/{cases}; heuristic matches cheaper sparse route {cheap_matches}/{cases}')
    print(f'PASS {checks} mass comparisons; {bound_checks} pair bound/equality checks; {cases} budget boundary pairs; selector paid multiplication wins {wins}/{cases}; dense and cancellation controls')

if __name__=='__main__':
    main()
