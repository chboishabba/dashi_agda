#!/usr/bin/env python3
"""Independent integer conditional-moment/one-hot dual probe.
NumPy is for independent arithmetic verification, not product semantics.
"""
from itertools import product, permutations
from collections import Counter
import numpy as np

HARD='100007090030020008009600500005300900010080002600004000300000010040000007007000300'
def topology(n):
    m=n*n
    inc=np.array([(r*m+c,m*m+r*m+d,2*m*m+c*m+d,3*m*m+((r//n)*n+c//n)*m+d)
                  for r,c,d in product(range(m),repeat=3)])
    return inc

def restrict(inc,live,u,i,v):
    l=live.copy();u=u.copy();l[i]=False
    if v:
        u[inc[i]]=False;l &= u[inc].all(axis=1)
    return l,u

def singleton(inc,live,u,trace):
    while True:
        counts=np.bincount(inc[live].ravel(),minlength=len(u))
        if np.any(u&(counts==0)):return live,u,False
        single=np.flatnonzero(u&(counts==1))
        if not len(single):return live,u,True
        i=int(np.flatnonzero(live&np.any(inc==single[0],axis=1))[0])
        trace.append(i);live,u=restrict(inc,live,u,i,True)

def acquire(inc,l,u,budget=256):
    m2=len(u)//4;ids=np.flatnonzero(l);qq=inc[ids];w=np.zeros(len(u),dtype=np.int64)
    groups=[np.flatnonzero(qq[:,0]==q) for q in np.flatnonzero(u[:m2])]
    if any(not len(g) for g in groups):return 'empty',w,0
    for t in range(budget):
        a=w[qq].sum(axis=1)
        y=np.array([g[np.argmax(a[g])] for g in groups],dtype=int)
        rhs=w.sum();hi=a[y].sum()
        if rhs>hi:return 'dual',w,t+1
        w+=u.astype(np.int64)-np.bincount(qq[y].ravel(),minlength=len(u))
    return 'none',w,budget

def gap(inc,l,u,w):
    assert np.all(w[~u]==0)
    a=w[inc].sum(axis=1)
    hi=sum(a[l&(inc[:,0]==q)].max() for q in np.flatnonzero(u[:len(u)//4]))
    return int(w.sum()),int(hi)

def oracle4():
    boards=[]
    for b in product(permutations(range(4)),repeat=4):
        if all(len({b[r][c] for r in range(4)})==4 for c in range(4)) and all(len({b[r][c] for r in range(br,br+2) for c in range(bc,bc+2)})==4 for br in (0,2) for bc in (0,2)):
            boards.append({(r*4+c)*4+b[r][c] for r,c in product(range(4),repeat=2)})
    assert len(boards)==288
    inc=topology(2);rng=np.random.default_rng(369);counts=Counter()
    for seed in range(128):
        base=boards[seed%288];l=rng.random(64)<(.55+.004*(seed%90));u=np.ones(64,bool);fixed=set()
        if seed%2==0:l[list(base)]=True
        for i in sorted(base)[:seed%4]:
            if l[i]:l,u=restrict(inc,l,u,i,True);fixed.add(i)
        expected=[b for b in boards if fixed<=b and all(l[i] or i in fixed for i in b)]
        counts['feasible']+=bool(expected)
        for i in np.flatnonzero(l)[:8]:
            for v in (False,True):
                counts['conditionals']+=1
                l2,u2=restrict(inc,l,u,i,v);trace=[];l2,u2,ok=singleton(inc,l2,u2,trace)
                actual=[b for b in expected if (i in b)==v]
                if not ok:
                    assert not actual;counts['singleton_cert']+=1;continue
                kind,w,steps=acquire(inc,l2,u2,256);counts['rounds']+=steps
                if kind=='dual':
                    assert not actual;counts['dual_cert']+=1
                    rhs,hi=gap(inc,l2,u2,w);assert rhs>hi
                elif kind=='empty':assert not actual;counts['empty']+=1
                else:counts['unresolved']+=1
    print(dict(counts))
    assert counts==Counter(feasible=77,conditionals=2048,rounds=228864,unresolved=894,singleton_cert=1154)

def hard():
    inc=topology(3);l=np.ones(729,bool);u=np.ones(324,bool);fixed=[]
    for j,d in enumerate(HARD):
        if d!='0':
            i=j*9+int(d)-1;assert l[i];fixed.append(i);l,u=restrict(inc,l,u,i,True)
    l,u,ok=singleton(inc,l,u,fixed);assert ok and len(fixed)==24 and l.sum()==216
    # Exact rational positive occupancy witness discovered by LP, verified
    # here independently with integer numerators and denominator 12.
    sparse=[(13,4),(14,8),(19,10),(21,1),(25,1),(30,1),(34,11),(38,1),(39,3),(40,8),(55,2),(57,7),(59,3),(74,11),(77,1),(84,3),(85,8),(87,1),(102,8),(104,4),(108,8),(112,4),(134,12),(135,4),(138,1),(140,2),(141,5),(149,6),(150,6),(163,2),(168,10),(177,1),(178,11),(198,4),(201,8),(209,11),(214,1),(226,10),(228,1),(231,1),(234,8),(236,1),(237,3),(244,3),(246,6),(250,3),(253,8),(258,3),(259,1),(279,3),(285,9),(288,9),(289,1),(293,2),(309,4),(313,8),(318,2),(320,10),(327,3),(330,1),(332,8),(344,9),(345,3),(355,6),(357,2),(359,4),(373,2),(374,10),(381,3),(383,2),(384,7),(389,3),(390,3),(391,4),(393,2),(420,8),(422,4),(424,1),(425,3),(430,8),(433,11),(438,1),(445,4),(449,8),(459,8),(466,4),(470,9),(474,3),(477,4),(481,8),(496,1),(499,4),(503,7),(505,1),(509,8),(511,3),(516,3),(519,9),(525,1),(527,4),(528,3),(530,4),(535,4),(538,8),(541,10),(543,1),(547,1),(561,7),(562,4),(566,1),(571,4),(574,4),(575,4),(595,1),(598,2),(601,1),(602,8),(605,11),(608,1),(613,11),(614,1),(626,5),(628,7),(634,6),(635,6),(649,7),(655,5),(658,3),(661,4),(662,4),(665,1),(675,4),(678,8),(684,5),(689,7),(693,3),(697,6),(700,3),(712,2),(714,4),(715,2),(718,4),(725,1),(728,11)]
    sums=np.zeros(324,dtype=np.int64)
    for i,v in sparse:
        assert l[i] and 0<v<=12
        sums[inc[i]]+=v
    assert np.array_equal(sums,12*u) and dict(sparse)[613]==11
    l2,u2=restrict(inc,l,u,613,True);trace=[];l2,u2,ok=singleton(inc,l2,u2,trace)
    assert ok and trace==[605,74,209,433,34] and l2.sum()==171
    kind,w,steps=acquire(inc,l2,u2,1024);assert kind=='dual' and steps==803
    rhs,hi=gap(inc,l2,u2,w);assert (rhs,hi,int(w@w))==(0,-6,35322)
    print('hard exact fractional 11/12; conditional gap',rhs-hi,'norm',int(w@w),'rounds',steps)

if __name__=='__main__':
    oracle4();hard()
