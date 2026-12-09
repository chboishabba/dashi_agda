#!/usr/bin/env python3
"""Exact signed path filling for the native dyadic link block map."""
from collections import Counter
from itertools import product


def check(M):
    L=2*M
    def step(x,i): return tuple((v+(j==i))%L for j,v in enumerate(x))
    def walk(x,w):
        out=Counter()
        for i in w:
            out[x,i]+=1; x=step(x,i)
        return out,x
    def plaquette(x,i,j):
        assert i<j
        a,_=walk(x,[i,j]); b,_=walk(x,[j,i]); a.subtract(b)
        return a
    columns=Counter(); rows=0; count=0
    for x in product(range(L),repeat=4):
        root=tuple(v-v%2 for v in x)
        for i in range(4):
            y=step(x,i); endroot=tuple(v-v%2 for v in y)
            w=[j for j in range(4) if x[j]%2]+[i]
            target=([i,i] if x[i]%2 else [])+[j for j in range(4) if y[j]%2]
            original,end=walk(root,w); desired,end2=walk(root,target)
            assert end==end2==y; count+=1
            fillings=Counter()
            for k,t in enumerate(target):
                q=w.index(t,k)
                while q>k:
                    a,b=w[q-1:q+1]; assert a!=b
                    _,z=walk(root,w[:q-1])
                    p=(z,min(a,b),max(a,b)); fillings[p]+=1 if a<b else -1
                    w[q-1:q+1]=[b,a]; q-=1
            assert w==target; count+=1
            residual=original.copy(); residual.subtract(desired)
            reconstructed=Counter()
            for (z,a,b),c in fillings.items():
                for e,k in plaquette(z,a,b).items(): reconstructed[e]+=c*k
            assert all(residual[e]==reconstructed[e] for e in residual.keys()|reconstructed.keys()); count+=1
            row=sum(map(abs,fillings.values())); assert row<=6; count+=1
            rows=max(rows,row)
            for p,c in fillings.items(): columns[p]+=abs(c)
    col=max(columns.values()); assert col<=12; count+=1
    return count,rows,col

if __name__=='__main__':
    total=0
    for M in (2,3,4):
        count,r,c=check(M);total+=count
        print(f'M={M}: {count} exact checks, row={r}, column={c}, squared bound={r*c}')
    print(f'PASS: {total} exact checks')
