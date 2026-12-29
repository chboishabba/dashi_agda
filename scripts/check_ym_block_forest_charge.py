"""Exact comb-tree filling, quaternion holonomy and witness multiplicity controls."""
from itertools import product
from collections import Counter
from fractions import Fraction as Q
from random import Random


def add(x,i,n=1):
    y=list(x);y[i]+=n;return tuple(y)


def path(x):
    return [i for i,n in enumerate(x) for _ in range(n)]


def fill(x,i):
    """Faces (base, i, j), commutations of final i through higher axes."""
    for j in range(len(x)-1,i,-1):
        for t in range(x[j]-1,-1,-1):
            z=tuple(x[k] if k<j else t if k==j else 0 for k in range(len(x)))
            yield z,i,j


def walk(word,d):
    x=(0,)*d;edges=Counter()
    for i in word:
        edges[x,i]+=1;x=add(x,i)
    return +edges


def qmul(a,b):
    w,x,y,z=a;s,i,j,k=b
    return (w*s-x*i-y*j-z*k,w*i+x*s+y*k-z*j,w*j-x*k+y*s+z*i,w*k+x*j-y*i+z*s)


def inv(a):return (a[0],-a[1],-a[2],-a[3])


def norm2(a,b):return sum((x-y)**2 for x,y in zip(a,b))


ONE=(Q(1),Q(0),Q(0),Q(0))
G=[ONE,(Q(3,5),Q(4,5),Q(0),Q(0)),(Q(5,13),Q(0),Q(12,13),Q(0)),(Q(8,17),Q(0),Q(0),Q(15,17))]


def hol(U,word,d):
    x=(0,)*d;h=ONE
    for i in word:
        h=qmul(h,U[x,i]);x=add(x,i)
    return h


def main():
    count=0;maxima=[]
    for d in (2,3,4):
        for b in range(2,6):
            multiplicity=Counter()
            for x in product(range(b),repeat=d):
                for i in range(d):
                    if x[i]==b-1:continue
                    fs=list(fill(x,i));multiplicity.update(fs)
                    assert len(fs)==sum(x[i+1:])<= (d-1)*(b-1);count+=1
                    boundary=walk(path(x)+[i],d);boundary.subtract(walk(path(add(x,i)),d))
                    faces=Counter()
                    for z,a,j in fs:
                        faces[z,j]+=1;faces[add(z,j),a]+=1
                        faces[z,a]-=1;faces[add(z,a),j]-=1
                    assert all(boundary[k]==faces[k] for k in boundary.keys()|faces.keys());count+=1
            assert max(multiplicity.values(),default=0)<=b**(d-1);count+=1
            maxima.append((d,b,max(multiplicity.values(),default=0)))
    rng=Random(369);d=4;b=3
    for trial in range(8):
        U={(x,i):rng.choice(G) for x in product(range(b),repeat=d) for i in range(d) if x[i]+1<b}
        for x,i in U:
            a=hol(U,path(x)+[i],d);target=hol(U,path(add(x,i)),d)
            fs=list(fill(x,i));w=path(x)+[i];total=Q(0)
            for z,ii,j in fs:
                pos=len(path(z));assert w[pos:pos+2]==[j,ii];count+=1
                w2=w[:pos]+[ii,j]+w[pos+2:]
                p=qmul(U[z,j],U[add(z,j),ii]);q=qmul(U[z,ii],U[add(z,ii),j])
                err=norm2(p,q);assert norm2(hol(U,w,d),hol(U,w2,d))==err;count+=1
                total+=err;w=w2
            assert w==path(add(x,i));assert norm2(a,target)<=len(fs)*total;count+=2
    print(count,'exact assertions PASS; maximum witness multiplicities',maxima)

if __name__=='__main__':main()
