#!/usr/bin/env python3
"""Reachable-state falsification, not an endpoint proof; original solver imported."""
import argparse,json
from fractions import Fraction
from itertools import product
from random import Random
from pathlib import Path
from check_pnp_affine_normal_components import canon,chart,simplify,satisfies,Budget,Exhausted
from check_pnp_adaptive_signed_escape import point
from check_pnp_signed_moment_filter import ternary_pair_point,affine_unit_point

def parity_graph(edges,plant):
    n=len(edges); masks=[sum(1<<i for i,e in enumerate(edges) if v in e) for v in sorted(set(sum((list(e) for e in edges),[])))];F=tuple(((a,1^((a&plant).bit_count()%2)),) for a in masks)
    cnf=[]
    for ((a,b),) in F:
        ix=[i for i in range(n) if a>>i&1]
        for bits in product(range(2),repeat=len(ix)):
            if sum(bits)%2==b:cnf.append(canon((1<<i,x) for i,x in zip(ix,bits)))
    return F,tuple(cnf)

def planted(n,m,rng,plant):
    F=[]
    for _ in range(m):
        ix=rng.sample(range(n),3);b=[rng.randrange(2) for _ in ix]
        if all((plant>>i&1)==v for i,v in zip(ix,b)):b[0]^=1
        F.append(canon((1<<i,v) for i,v in zip(ix,b)))
    return tuple(F)

def gate_fixture(n,s):
    """Local forbidden-flat clauses for padded legal standard circuits, no free constants."""
    nv=0; F=[]; planted=0
    def alloc(k,value=0):
        nonlocal nv,planted
        bits=tuple(range(nv,nv+k));planted|=value<<nv;nv+=k;return bits
    def val(x,ix):return sum(((x>>i)&1)<<j for j,i in enumerate(ix))
    def constraint(ix,ok):
        ix=tuple(sorted(set(ix)))
        for x in range(1<<len(ix)):
            assignment=sum(((x>>j)&1)<<i for j,i in enumerate(ix))
            if not ok(assignment):F.append(canon((1<<i,(assignment>>i)&1) for i in ix))
    choices=[]
    # Planted AND of first two inputs, followed by NOT of that result.
    for i in range(s):
        w=n+i;k=(w-1).bit_length();a=alloc(k,0 if i==0 else w-1);b=alloc(k,1 if i==0 else w-1);op=alloc(2,0 if i==0 else 2)
        def legal(x,a=a,b=b,op=op,w=w):
            A,B,O=val(x,a),val(x,b),val(x,op)
            return A<w and B<w and O<3 and (O!=2 or A==B)
        constraint(a+b+op,legal);choices.append((a,b,op))
    out=alloc((n+s-1).bit_length(),n+s-1);constraint(out,lambda x:val(x,out)<n+s)
    target=0
    for addr in range(1<<n):
        vs=[(addr>>i)&1 for i in range(n)];aux=[]
        for i,(a,b,op) in enumerate(choices):
            y=(vs[0]&vs[1]) if i==0 else 1-vs[-1];v=alloc(1,y);prior=tuple(aux);aux+=list(v);vs.append(y)
            def consistent(x,a=a,b=b,op=op,v=v,prior=prior,addr=addr):
                A,B,O=val(x,a),val(x,b),val(x,op);w=n+len(prior)
                if A>=w or B>=w or O>=3 or (O==2 and A!=B):return True
                z=[(addr>>j)&1 for j in range(n)]+[(x>>j)&1 for j in prior]
                want=(z[A]&z[B]) if O==0 else (z[A]|z[B]) if O==1 else 1-z[A]
                return val(x,v)==want
            constraint(a+b+op+prior+v,consistent)
        wanted=vs[-1];target|=wanted<<addr
        def correct(x,aux=tuple(aux),wanted=wanted,addr=addr):
            j=val(x,out);z=[(addr>>i)&1 for i in range(n)]+[(x>>i)&1 for i in aux]
            return j>=len(z) or z[j]==wanted
        constraint(out+tuple(aux),correct)
    assert satisfies(planted,(),F)
    return nv,tuple(F),planted,target

def serial(psi):return [[list(map(list,A)),str(w)] for A,w in psi.items()]

def fixtures():
    rng=Random(791);cases=[]
    for name,edges in [('K4',[(i,j) for i in range(4) for j in range(i+1,4)]),('K33',[(i,j) for i in range(3) for j in range(3,6)]),('cube',[(i,i^(1<<j)) for i in range(8) for j in range(3) if i<(i^(1<<j))]),('Petersen',[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)])]:
        n=len(edges);p=rng.randrange(1<<n);F,C=parity_graph(edges,p)
        cases.extend([(name+'-xor',n,F,p),(name+'-cnf',n,C,p)])
    for n in (6,8,10):
        for j in range(2):
            p=rng.randrange(1<<n);cases.append((f'planted-{n}-{j}',n,planted(n,round(4.25*n),rng,p),p))
    for ni,s in [(2,1),(3,1),(2,2)]:
        n,F,p,target=gate_fixture(ni,s);cases.append((f'local-gate-mcsp-{ni}-{s}',n,F,p))
    return cases

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--receipt',type=Path,default=Path('pnp_reachable_terminal_local.json'))
    parser.add_argument('--cap',type=int,default=300000)
    parser.add_argument('--widths',type=int,nargs='+',default=[4,8])
    args=parser.parse_args();rows=[];bypasses=[]
    def checkpoint():
        tmp=args.receipt.with_suffix('.tmp');tmp.write_text(json.dumps({'raw':rows,'affine_exits':bypasses},indent=2)+'\n');tmp.replace(args.receipt)
    for name,n,F,p in fixtures():
        assert satisfies(p,(),F)
        if name.endswith(('-xor','-cnf')):
            B=Budget(args.cap);H=simplify(F,B);q=affine_unit_point(n,H,B)
            assert q is not None and satisfies(q[0],(),F)
            bypasses.append({'name':name,'source_clauses':len(F),'reduced_clauses':len(H),'witness':q[0],'work':sum(B.stats.values())})
            checkpoint()
        for width in args.widths:
            B=Budget(args.cap);events=[];status='UNKNOWN'
            try:
                q=ternary_pair_point(n,F,B,width,True,lambda *e:events.append(e))
                if q is not None:assert satisfies(q[0],(),F);status='WITNESS'
                elif events and events[-1][0]=='width_refusal':status='WIDTH'
            except Exhausted:status='BUDGET'
            stages=[e for e in events if e[0]=='stage']
            assert all(len(e[2])<=width and point(e[2],p)==1 for e in stages)
            assert all(a[3]<=b[3] for a,b in zip(stages,stages[1:]))
            row={'name':name,'n':n,'m':len(F),'width':width,'plant':p,'status':status,'stages':len(stages),'work':sum(B.stats.values())}
            if status=='WIDTH':
                _,j,psi,d=events[-1];row.update({'stage':j,'psi':serial(psi),'energy':str(d),'source':F})
            rows.append(row);checkpoint();print(name,width,status,len(stages),row['work'],flush=True)
            if name=='K4-xor' and width==4 and status=='WIDTH':
                R=canon(((7,1),(25,0)))
                assert all(point(psi,x)==int(all((a&x).bit_count()%2==b for a,b in R)) for x in range(1<<n))
    print('DONE',len(rows),'raw routes;',len(bypasses),'affine exits',flush=True)

if __name__=='__main__':main()
