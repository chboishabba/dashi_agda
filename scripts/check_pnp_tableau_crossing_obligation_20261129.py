"""Decoded local tape tableau referee for the EXISTING separated equality run.
Not the native Cook binary exporter or an unrestricted SAT lower bound.
"""
import inspect
from collections import Counter
from itertools import product
from check_pnp_multicut_crossing_campaign import run

def recorder():
    s=inspect.getsource(run)
    changes=[('def run(', 'def recorded('),('    def move(p,d,write=None):','    snapshots=[(q,i,tuple(tape[j] for j in range(len(tape))))]\n    def move(p,d,write=None):'),('        i=j\n','        i=j\n        snapshots.append((q,i,tuple(tape[j] for j in range(len(tape)))))\n'),('    return ok,steps,crossing,out','    return ok,steps,crossing,out,snapshots')]
    for a,b in changes:assert s.count(a)==1;s=s.replace(a,b)
    ns={};exec(compile(s,'<instrumented original run>','exec'),ns);return ns['recorded']

def rule(q,a):
    # Independent check of the existing finite rule inventory on legal rows.
    if q=='scan':
        if a=='#':return ('halt',True)
        if a=='X':return q,1,a
        assert a in (0,1);return ('gap',a),1,'X'
    if isinstance(q,tuple) and q[0]=='gap':return (('right',q[1]) if a=='#' else q),1,a
    if isinstance(q,tuple) and q[0]=='right':
        if a in ('#','Y'):return q,1,a
        if a==q[1]:return 'return',-1,'Y'
        return 'halt',False
    assert q=='return'
    return ('scan',1,a) if a=='^' else (q,-1,a)

def local_cell(row,j):
    q,i,tape=row;a=tape[j];heads=[]
    for p in range(max(0,j-1),min(len(tape),j+2)):
        if p!=i:continue
        nq,d,w=rule(q,tape[p]);assert d in (-1,1)
        if p==j:a=w
        if p+d==j:heads.append(nq)
    assert len(heads)<=1
    return a,heads[0] if heads else None

def check(recorded,x,y,g,C):
    ok,T,K,W,rows=recorded(x,y,g);assert (ok,T,K,W)==run(x,y,g)
    assert len(rows)==T+1 and rows[0]==('scan',1,('^',)+tuple(x)+('#',)*g+tuple(y)+('$',))
    cuts=tuple(range(len(x),len(x)+g+1));events={c:[] for c in cuts};paid=set()
    for t,(old,new) in enumerate(zip(rows,rows[1:])):
        q,i,tape=old;nq,j,ntape=new
        for p,a in enumerate(ntape):assert local_cell(old,p)==(a,nq if p==j else None);C['local_windows']+=1
        assert abs(i-j)==1;C['rows']+=1
        cut=min(i,j)
        if cut in events:
            assert t not in paid;paid.add(t);events[cut].append((nq,j-i));C['crossings']+=1
    q,i,tape=rows[-1];assert rule(q,tape[i])==('halt',ok)
    assert len(paid)==K<=T
    for c,word in zip(cuts,W):assert tuple(events[c])+((('halt',ok),int(i>c)),)==word
    C['runs']+=1
    return W

def main():
    C=Counter();rec=recorder()
    for n in range(1,8):
        A=list(product(range(2),repeat=n));g=n;D=[check(rec,x,x,g,C) for x in A]
        for j in range(g+1):assert len({w[j] for w in D})==len(A);C['diagonal_cut_words']+=len(A)
        if n<=5:
            for x,y in product(A,repeat=2):
                if x!=y:check(rec,x,y,g,C)
        else:
            for x in A:check(rec,x,(1-x[0],)+x[1:],g,C)
    print(dict(C))
if __name__=='__main__':main()
