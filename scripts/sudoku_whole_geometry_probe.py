#!/usr/bin/env python3
"""Independent geometric table producer and different cell-order receiver."""
from collections import defaultdict, Counter
from itertools import product, permutations
from random import Random
from time import monotonic
from hashlib import sha1
from pathlib import Path

HARD = '100007090030020008009600500005300900010080002600004000300000010040000007007000300'

def topology(n):
    m=n*n; h=m*m
    inc=[(r*m+c,h+r*m+d,2*h+c*m+d,3*h+((r//n)*n+c//n)*m+d) for r,c,d in product(range(m),repeat=3)]
    rows=[set() for _ in range(4*h)]
    for i,qs in enumerate(inc):
        for q in qs: rows[q].add(i)
    return inc,rows

def residual(n,clues):
    m=n*n; inc,rows=topology(n); live=set(range(len(inc))); u=set(range(len(rows))); fixed=[]
    def choose(i):
        if i not in live:return False
        fixed.append(i)
        for q in inc[i]:
            u.remove(q);live.difference_update(rows[q])
        return True
    for cell,d in enumerate(clues):
        if d and not choose(cell*m+d-1):return None
    while True:
        supports=[(len(rows[q]&live),q) for q in u]
        if not supports:break
        k,q=min(supports)
        if k==0:return None
        if k>1:break
        assert choose(next(iter(rows[q]&live)))
    return inc,rows,live,u,fixed

def local(n,live,u,b):
    m=n*n;h=m*m
    qs={q for q in u if (q<2*h and q%h//(m*n)==b) or (q>=3*h and (q-3*h)//(m*n)==b)}
    return {i for i in live if i//(m*m*n)==b},qs

def insert(tab,mask,chosen):
    if len(tab[mask])<2:tab[mask].append(tuple(sorted(chosen)))

def table_fibres(n,inc,rows,ids,qs):
    h=n**4;tab=defaultdict(list);visits=0
    def rec(l,u,mask,chosen):
        nonlocal visits
        visits+=1
        if not u:insert(tab,mask,chosen);return
        q=min(u,key=lambda q:(len(rows[q]&l),q))
        for i in sorted(rows[q]&l):
            bit=1<<(inc[i][2]-2*h)
            assert not mask&bit
            nl=l.copy()
            for q2 in inc[i]:nl.difference_update(rows[q2])
            rec(nl,u-set(inc[i]),mask|bit,chosen+[i])
    rec(ids,qs,0,[])
    return tab,visits

def table_cells(n,inc,rows,ids,qs):
    h=n**4;tab=defaultdict(list);visits=0
    cells=sorted((q for q in qs if q<h),key=lambda q:(len(rows[q]&ids),q))
    candidates=[sorted(rows[q]&ids) for q in cells]
    masks=[sum(1<<q for q in t) for t in inc];required=sum(1<<q for q in qs)
    def rec(at,used,mask,chosen):
        nonlocal visits
        visits+=1
        if at==len(cells):
            if used&required==required:insert(tab,mask,chosen)
            return
        for i in candidates[at]:
            if not used&masks[i]:rec(at+1,used|masks[i],mask|(1<<(inc[i][2]-2*h)),chosen+[i])
    rec(0,0,0,[])
    return tab,visits

def verify_table(n,inc,ids,qs,tab,other):
    h=n**4
    assert {k:len(v) for k,v in tab.items()}=={k:len(v) for k,v in other.items()}
    for k,ws in tab.items():
        assert 1<=len(ws)<=2 and len(set(ws))==len(ws)
        for v in ws:
            assert set(v)<=ids and len(v)==len(set(v))
            used=[q for i in v for q in inc[i]]
            assert len(used)==len(set(used)) and qs<=set(used)
            assert k==sum(1<<(q-2*h) for q in used if 2*h<=q<3*h)

def join(tabs,full):
    if any(not tab for tab in tabs):return [],0,0
    ordered=sorted(tabs,key=len);out=[];checks=matches=0
    if len(ordered)==2:
        for a,x in ordered[0].items():
            checks+=1
            if a&~full:continue
            y=ordered[1].get(full^a)
            if y is not None:
                matches+=1
                for t in product(x,y):
                    if len(out)<2:out.append(tuple(sorted(sum(t,()))))
    else:
        for a,x in ordered[0].items():
            for b,y in ordered[1].items():
                checks+=1
                if a&b or (a|b)&~full:continue
                z=ordered[2].get(full^(a|b))
                if z is not None:
                    matches+=1
                    for t in product(x,y,z):
                        if len(out)<2:out.append(tuple(sorted(sum(t,()))))
    return out,checks,matches

def solve(n,clues):
    res=residual(n,clues)
    if res is None:return [],None
    inc,rows,live,u,fixed=res;m=n*n;h=m*m;tabs=[];stats=[]
    for b in range(n):
        ids,qs=local(n,live,u,b)
        a,v=table_fibres(n,inc,rows,ids,qs);other,w=table_cells(n,inc,rows,ids,qs)
        verify_table(n,inc,ids,qs,a,other)
        stats.append((v,w,len(a),sum(map(len,a.values()))));tabs.append(a)
    full=sum(1<<(q-2*h) for q in u if 2*h<=q<3*h)
    ws,checks,matches=join(tabs,full);boards=[]
    for v in ws:
        used=[q for i in fixed+list(v) for q in inc[i]]
        assert len(used)==4*h and len(set(used))==4*h
        board=[0]*h
        for i in fixed+list(v):board[i//m]=i%m+1
        assert all(not d or d==v for d,v in zip(clues,board));boards.append(tuple(board))
    return boards,(len(fixed),len(live),stats,checks,matches)

def main():
    start=monotonic();all4=[]
    for b in product(permutations(range(1,5)),repeat=4):
        if all(len({b[r][c] for r in range(4)})==4 for c in range(4)) and all(len({b[r][c] for r in range(br,br+2) for c in range(bc,bc+2)})==4 for br in (0,2) for bc in (0,2)):
            all4.append(sum(b,()))
    assert len(all4)==288
    rng=Random(369);counts=Counter();prod_visits=recv_visits=pair_checks=0
    for seed in range(512):
        clues=[d if rng.randrange(100)<(seed%80) else 0 for d in all4[seed%288]]
        if seed%5==0:clues[seed%16]=seed%4+1
        if seed%11==0:clues[rng.randrange(16)]=rng.randrange(1,5)
        expected=[b for b in all4 if all(not c or c==d for c,d in zip(clues,b))]
        boards,st=solve(2,clues)
        assert len(boards)==min(2,len(expected)) and len(set(boards))==len(boards) and all(b in expected for b in boards)
        counts[len(boards)]+=1
        if st is not None:
            prod_visits+=sum(x[0] for x in st[2]);recv_visits+=sum(x[1] for x in st[2]);pair_checks+=st[3]
    print('4x4 cases=512 statuses',dict(counts),'producer/receiver/join',prod_visits,recv_visits,pair_checks)
    boards,st=solve(3,list(map(int,HARD)))
    assert len(boards)==1 and boards[0][68]==5
    assert [x[2] for x in st[2]]==[136,250,6582] and st[3:]==(34000,1)
    print('hard',st,'solution',''.join(map(str,boards[0])))
    print('elapsed',round(monotonic()-start,3),'s')
    raw=Path(__file__).read_bytes();print('git blob',sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest())

if __name__=='__main__':main()
