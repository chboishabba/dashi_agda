"""Finite classifier regression only; no cultural authority or source-image claim."""
from itertools import product
from collections import Counter

def access(t): return tuple(x==1 for x in t)
def circuits(t): return 1+sum(x==-1 for x in t)
def swap(t): return (t[1],t[0],*t[2:])
def antipode(t): return tuple(-x for x in t)

def main():
    X=list(product((-1,0,1),repeat=4))
    counts=Counter(); mono=Counter()
    for t in X:
        a=access(t)
        u=access(swap(t))
        assert u==(a[1],a[0],*a[2:])
        assert circuits(swap(t))==circuits(t)
        assert (a[0] and a[1])==(u[0] and u[1])
        assert (a[0]!=a[1])==(u[0]!=u[1])
        counts[a[:2]]+=1
        if circuits(t)==1: mono[a[:2]]+=1
    assert counts=={(False,False):36,(False,True):18,(True,False):18,(True,True):9}
    assert mono=={(False,False):4,(False,True):4,(True,False):4,(True,True):4}
    r=(1,0,0,0)
    assert (access(swap(r)),circuits(swap(r)))==((False,True,False,False),1)
    assert (access(antipode(r)),circuits(antipode(r)))==((False,False,False,False),2)
    print("81/81 swap, common and disagreement comparisons PASS")
    print("all demand classes",counts,"monolinear",mono)
    print("role exchange != geometric antipode PASS")

if __name__=='__main__': main()
