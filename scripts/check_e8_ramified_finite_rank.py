"""JMD/DASHI exact finite-rank replay of original LST-first ternary Field.
Independent executable control, not Agda or Lean kernel acceptance.
"""
from fractions import Fraction as Q
from itertools import product


def rank(xs):
    return sum((t+1)*3**j for j,t in enumerate(xs))


def unrank(n,i):
    if n==0:
        assert i==0
        return ()
    q,r=divmod(i,3)
    return (r-1,)+unrank(n-1,q)


def build(n,f,p=()):
    if n==0:return f(p)
    return tuple(build(n-1,f,p+(t,)) for t in (-1,0,1))


def at(f,xs):
    for t in xs:f=f[t+1]
    return f


def flatten(n,f):return [at(f,unrank(n,i)) for i in range(3**n)]
def inflate(n,v):return build(n,lambda x:v[rank(x)])
def mean(f):return sum(map(mean,f),Q(0))/3 if isinstance(f,tuple) else f


def inner(f,g):
    if not isinstance(f,tuple):return f*g
    return sum((inner(a,b) for a,b in zip(f,g)),Q(0))/3


def ref(n,x,p=()):
    return build(n,lambda y:Q(3**n)*(int(y==x)-int(y==p)))


def main():
    count=0;dot_count=0
    for n in range(9):
        words=list(product((-1,0,1),repeat=n))
        assert sorted(map(rank,words))==list(range(3**n))
        assert all(unrank(n,rank(x))==x for x in words)
        assert all(rank(unrank(n,i))==i for i in range(3**n))
        count+=len(words)
        for s in range(3):
            f=build(n,lambda x:Q((17*rank(x)+s*23)%47-23,7))
            g=build(n,lambda x:Q((11*rank(x)+s*13)%31-15,11))
            a,b=flatten(n,f),flatten(n,g)
            assert inflate(n,a)==f and inflate(n,b)==g
            assert mean(f)==sum(a)/len(a)
            assert inner(f,g)==sum(x*y for x,y in zip(a,b))/len(a)
            assert inner(f,f)==sum(x*x for x in a)/len(a)
            dot_count+=1
    anchor=(0,)*4;assert rank(anchor)==40
    f=build(4,lambda x:Q((17*rank(x))%43-21,7));v=flatten(4,f)
    contrast={i:inner(f,ref(4,unrank(4,i),anchor)) for i in range(81) if i!=40}
    assert all(d==v[i]-v[40] for i,d in contrast.items())
    base=mean(f)-sum(contrast.values())/81
    assert [base+contrast.get(i,0) for i in range(81)]==v
    swap=lambda i:40 if i==0 else 0 if i==40 else i
    p=[v[swap(i)] for i in range(81)]
    assert p[0]==v[40] and sum(p)==sum(v) and sum(x*x for x in p)==sum(x*x for x in v)
    assert all(swap(swap(i))==i for i in range(81))
    # Negative control: lexicographic tree order != LST-first rank.
    assert rank((-1,-1,-1,0))==27 and rank((0,-1,-1,-1))==1
    print(f'PASS {count} address roundtrips; {dot_count} field mean/inner/energy groups; 80 anchor contrasts; rank-40 swap and ordering control')
if __name__=='__main__':main()
