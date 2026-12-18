from itertools import product, combinations_with_replacement
from sympy import GF
from sympy.polys.matrices import DomainMatrix
from random import Random

def dot(a,b):return sum(x*y for x,y in zip(a,b))%3

def pair(a,b):
    return [a[i]*b[j]%3 if i==j else (a[i]*b[j]+a[j]*b[i])%3 for i,j in combinations_with_replacement(range(len(a)),2)]

def affine(A):
    R,p=DomainMatrix.from_list([list(a)+[1] for a in A],GF(3)).rref()
    R=[[int(a)%3 for a in row] for row in R.to_list()]
    d=len(A[0]);assert d not in p
    free=[j for j in range(d) if j not in p];out=[]
    for z in product(range(3),repeat=len(free)):
        x=[0]*d
        for j,a in zip(free,z):x[j]=a
        for i,j in reversed(list(enumerate(p))):x[j]=(R[i][-1]-dot(R[i][:-1],x))%3
        assert all(dot(row,x)==1 for row in A);out.append(x)
    return out,len(p)

def matrix(v,k):
    G=[[0]*k for _ in range(k)]
    for a,(i,j) in zip(v,combinations_with_replacement(range(k),2)):G[i][j]=G[j][i]=a
    return G

def counts(L):
    k=len(L[0]);A=[pair(a,a) for a in L];V,rank=affine(A)
    actual=[x for x in product((1,2),repeat=k) if all(dot(a,x) for a in L)]
    closed=[];cols=0;defects=[]
    for v in V:
        Y=matrix(v,k);r=sum(Y[i][j]!=Y[i][0]*Y[0][j]%3 for i in range(1,k) for j in range(i,k));defects.append(r)
        x=tuple(Y[i][0] for i in range(k));assert (r==0)==all(Y[i][j]==x[i]*x[j]%3 for i in range(k) for j in range(k))
        if not r:
            assert all(dot(a,x) for a in L);closed.append(x)
        for b in L:
            y=tuple(dot(Y[i],b) for i in range(k))
            if all(dot(a,y) for a in L):assert all(y);cols+=1
    assert set(closed)=={x for x in actual if x[0]==1}
    return dict(k=k,rank=rank,states=len(V),actual=len(actual),closed=len(closed),columns=cols,min_defects=min(defects)), V,defects

if __name__=='__main__':
    k=5;axes=[tuple(int(i==j) for j in range(k)) for i in range(k)]
    L=axes+[(1,0,2,0,1),(1,2,0,2,1),(1,2,2,2,2),(0,1,2,2,1),(1,1,2,0,2),(1,0,1,2,1),(1,2,1,0,0)]
    a,V,defects=counts(L);assert a['states']==27 and a['actual']==a['closed']==a['columns']==0
    # All pair entries vary; even the forced-pair contraction cannot reject.
    assert all(len({dot(pair(x,y),v) for v in V})==3 for i,x in enumerate(L) for y in L[i+1:])
    # Exact triad law, plus a nonconservative cycle whose local edges all have support.
    for x,y,z in product((1,2),repeat=3):assert (x*y)*(y*z)%3==x*z%3
    assert (1*1*2)%3!=1
    P=axes+[(1,0,2,2,1),(1,2,0,2,0),(0,2,2,2,2),(2,1,0,2,1),(1,1,1,2,1)]
    positive,_,_=counts(P);assert positive['states']==243 and positive['closed']>0
    # Random satisfiable charts: include axes and choose extra forms active at a planted sign vector.
    rng=Random(369117);systems=states=solutions=0
    for k in range(1,5):
        axes=[tuple(int(i==j) for j in range(k)) for i in range(k)]
        for _ in range(32):
            w=[rng.choice((1,2)) for i in range(k)];P=[a for a in product(range(3),repeat=k) if dot(a,w)]
            L=axes+rng.sample(P,min(len(P),rng.randrange(1,8)))
            b,_,_=counts(L);systems+=1;states+=b['states'];solutions+=b['closed']
    print(dict(obstruction=a,positive=positive,forced_pairs=0,systems=systems,gram_states=states,normalized_solutions=solutions,triad_checks=8))
