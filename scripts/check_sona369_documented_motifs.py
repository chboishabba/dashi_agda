"""Source-grounded Sona geometry regressions; no narrative decoding claim.

CSUN Math, Sona: Math from Africa (2009), pp. 3-6:
https://www.csun.edu/~ac53971/pump/20091027_sona.pdf
Gerdes, FLM 10(1), 1990:
https://flm-journal.org/Articles/20FD8A59F34B4810242A18CB972A1A.pdf
"""
from collections import defaultdict
from math import gcd

def count(m,n):
    assert m>0 and n>0
    edges=[]; incidence=defaultdict(list)
    for x in range(m):
        for y in range(n):
            p=[(2*x+1,2*y),(2*x+2,2*y+1),(2*x+1,2*y+2),(2*x,2*y+1)]
            for a,b in zip(p,p[1:]+p[:1]):
                i=len(edges);edges.append((a,b))
                incidence[a].append((i,b));incidence[b].append((i,a))
    parent=list(range(len(edges)))
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]]
            i=parent[i]
        return i
    for p,es in incidence.items():
        if len(es)==2:
            parent[root(es[0][0])]=root(es[1][0])
        else:
            assert len(es)==4
            for i,q in es:
                j=next(j for j,r in es if (r[0]+q[0],r[1]+q[1])==(2*p[0],2*p[1]))
                parent[root(i)]=root(j)
    return len({root(i) for i in range(len(edges))})

def main():
    fixtures=(("antelope body",3,4,1),("tortoise body",3,3,3),("lioness body",3,10,1))
    for name,m,n,expected in fixtures:
        actual=count(m,n)
        assert actual==expected
        print(name,m,n,actual,"PASS")
    for m in range(1,28):
        for n in range(1,28):
            assert count(m,n)==gcd(m,n)
    print("rectangular mirror boundary: 729/729 PASS")
    # Dimensions/circuit count are not a narrative identifier:
    assert count(3,4)==count(3,10)==1
    print("antelope/lioness circuit-count collision: PASS")

if __name__=="__main__":
    main()
