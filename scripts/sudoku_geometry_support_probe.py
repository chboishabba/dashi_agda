#!/usr/bin/env python3
"""Full-support and direct-search controls for the coarse/fine band consumer."""
from sudoku_whole_geometry_probe import topology,residual,local,table_fibres,join,HARD
from itertools import permutations,product
from collections import Counter
from random import Random
from pathlib import Path
from hashlib import sha1

def productive(tabs,full):
    keys=[set() for _ in tabs];checks=0
    order=sorted(range(len(tabs)),key=lambda i:len(tabs[i]))
    if len(tabs)==2:
        a,b=order
        for x in tabs[a]:
            checks+=1
            if x&~full:continue
            y=full^x
            if y in tabs[b]:keys[a].add(x);keys[b].add(y)
    else:
        a,b,c=order
        for x in tabs[a]:
            for y in tabs[b]:
                checks+=1
                if x&y or (x|y)&~full:continue
                z=full^(x|y)
                if z in tabs[c]:keys[a].add(x);keys[b].add(y);keys[c].add(z)
    return keys,checks

def reopen(n,inc,rows,ids,qs,needed):
    h=n**4;cells=sorted((q for q in qs if q<h),key=lambda q:(len(rows[q]&ids),q))
    choices=[sorted(rows[q]&ids) for q in cells];masks=[sum(1<<q for q in t) for t in inc]
    required=sum(1<<q for q in qs);support=set();visits=checks=0
    def rec(at,used,mask,chosen):
        nonlocal visits,checks
        visits+=1;possible=False
        for key in sorted(needed):
            checks+=1
            if mask&~key==0:possible=True;break
        if not possible:return
        if at==len(cells):
            if mask in needed and used&required==required:support.update(chosen)
            return
        for i in choices[at]:
            if not used&masks[i]:rec(at+1,used|masks[i],mask|(1<<(inc[i][2]-2*h)),chosen+[i])
    if needed:rec(0,0,0,[])
    return support,visits,checks

def full_support(n,clues):
    res=residual(n,clues)
    if res is None:return set(),(0,0,0,0),set()
    inc,rows,live,u,fixed=res;h=n**4;tabs=[];regions=[]
    for b in range(n):
        ids,qs=local(n,live,u,b);tab,_=table_fibres(n,inc,rows,ids,qs)
        tabs.append(tab);regions.append((ids,qs))
    full=sum(1<<(q-2*h) for q in u if 2*h<=q<3*h)
    keys,pairs=productive(tabs,full);support=set(fixed) if all(keys) else set();naive=support.copy();visits=checks=0
    for b in range(n):
        needed=set()
        for k in keys[b]:
            ws=tabs[b][k];naive.update(i for v in ws for i in v)
            if len(ws)==1:support.update(ws[0])
            else:needed.add(k)
        ids,qs=regions[b];s,v,c=reopen(n,inc,rows,ids,qs,needed)
        support.update(s);visits+=v;checks+=c
    return support,(sum(map(len,keys)),pairs,visits,checks),naive

def direct(n,clues):
    res=residual(n,clues)
    if res is None:return 0,0
    inc,rows,live,u,fixed=res;visits=0
    def rec(l,qs):
        nonlocal visits
        visits+=1
        if not qs:return 1
        q=min(qs,key=lambda q:(len(rows[q]&l),q));out=0
        for i in sorted(rows[q]&l):
            nl=l.copy()
            for k in inc[i]:nl.difference_update(rows[k])
            out+=rec(nl,qs-set(inc[i]))
            if out>=2:return 2
        return out
    return rec(live,u),visits

def main():
    boards=[]
    for b in product(permutations(range(1,5)),repeat=4):
        if all(len({b[r][c] for r in range(4)})==4 for c in range(4)) and all(len({b[r][c] for r in range(br,br+2) for c in range(bc,bc+2)})==4 for br in (0,2) for bc in (0,2)):
            boards.append(sum(b,()))
    assert len(boards)==288
    rng=Random(369);cnt=Counter()
    for seed in range(512):
        clues=[d if rng.randrange(100)<(seed%80) else 0 for d in boards[seed%288]]
        if seed%5==0:clues[seed%16]=seed%4+1
        if seed%11==0:clues[rng.randrange(16)]=rng.randrange(1,5)
        expected=[b for b in boards if all(not c or c==d for c,d in zip(clues,b))]
        truth={i*4+d-1 for b in expected for i,d in enumerate(b)}
        support,st,naive=full_support(2,clues)
        assert support==truth and naive<=support
        cnt['cases']+=1;cnt['cap2_incomplete']+=naive!=support;cnt['missing_without_reopen']+=len(support-naive)
        for k,v in zip(('productive_keys','join_checks','reopen_visits','signature_checks'),st):cnt[k]+=v
    print(dict(cnt))
    sup,st,naive=full_support(2,[0]*16);assert len(sup)==64
    print('empty 4x4',len(sup),len(naive),st)
    clues=list(map(int,HARD));s,st,naive=full_support(3,clues);assert len(s)==81 and s==naive
    print('hard support',len(s),st,'direct status/visits',direct(3,clues))
    raw=Path(__file__).read_bytes();print('git blob',sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest())
if __name__=='__main__':main()
