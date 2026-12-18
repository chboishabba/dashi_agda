"""Independent exact regression for arbitrary-base residuals and relation joins."""
from itertools import product
from random import Random


def chart(x):
    return tuple(a-x[0] for a in x[1:])


def coarse(x):
    t=(*x,0)
    _,m,h=sorted(t)
    g=h-m
    return ((g,0),(0,g),(-g,-g))[t.index(h)]


def encode(x):
    out=[]
    for i in range(0,len(x),2):
        z=(x[i],x[i+1] if i+1<len(x) else 0)
        out.append((coarse(z),coarse(tuple(-v for v in z))))
    return tuple(out)


def decode(p,n):
    return tuple(a-b for u,v in p for a,b in zip(u,v))[:n]


def gaps(x):
    return tuple(b-a for a,b in zip(x,x[1:]))


def reopen(a,g):
    out=[a]
    for v in g:
        out.append(out[-1]+v)
    return tuple(out)


def conv(a,b):
    n=len(a)
    return tuple(sum(a[i]*b[(k-i)%n] for i in range(n)) for k in range(n))


def row_conv(a,b):
    row=(b[0],*reversed(b[1:]))
    out=[]
    for _ in a:
        out.append(sum(x*y for x,y in zip(a,row)))
        row=(row[-1],*row[:-1])
    return tuple(out)


def blocks(a,b,r,s):
    out=[0]*(r*s)
    for i,j,k,l in product(range(r),range(s),range(r),range(s)):
        q,c=divmod(i+k,r)
        out[c+r*((j+l+q)%s)]+=a[i+r*j]*b[k+r*l]
    return tuple(out)


rng=Random(369)
count=0
for n in range(2,9):
    for x in product((-1,0,1),repeat=n):
        a=chart(x)
        assert decode(encode(a),n-1)==a
        assert chart(tuple(v+7 for v in x))==a
        assert reopen(x[0],gaps(x))==x
        order=sorted(range(n),key=x.__getitem__)
        ordered=tuple(x[i] for i in order)
        z=reopen(ordered[0],gaps(ordered))
        assert all(z[j]==x[i] for j,i in enumerate(order))
        count+=1
products=0
for n in range(2,34):
    for _ in range(32):
        x=tuple(rng.randrange(-5,6) for _ in range(n))
        y=tuple(rng.randrange(-5,6) for _ in range(n))
        u=tuple(v+3 for v in x)
        v=tuple(w-2 for w in y)
        raw=chart(conv(x,y))
        assert row_conv(x,y)==conv(x,y)
        assert row_conv(u,y)==tuple(w+3*sum(y) for w in conv(x,y))
        assert row_conv(x,v)==tuple(w-2*sum(x) for w in conv(x,y))
        assert raw==chart(conv(u,v))
        assert raw==chart(conv((0,*decode(encode(chart(x)),n-1)),(0,*decode(encode(chart(y)),n-1))))
        products+=1
mixed=0
for r,s in ((2,2),(2,3),(3,3),(3,5),(3,9),(4,5)):
    for _ in range(32):
        x=tuple(rng.randrange(-5,6) for _ in range(r*s))
        y=tuple(rng.randrange(-5,6) for _ in range(r*s))
        assert blocks(x,y,r,s)==conv(x,y)
        mixed+=1
# Ternary finite selector: 1-(x-a)^2 in F3.
for x,u,v,w in product(range(3),repeat=4):
    assert sum((1-(x-a)**2)*b for a,b in enumerate((u,v,w)))%3==(u,v,w)[x]
# Compile a finite table recursively into polynomial selections.
def select(x,u,v,w):
    return sum((1-(x-a)**2)*b for a,b in enumerate((u,v,w)))%3


def evaluate_table(table, xs):
    if not xs:
        return table[0]
    width=len(table)//3
    return select(xs[0],*(evaluate_table(table[i*width:(i+1)*width],xs[1:]) for i in range(3)))


functions=0
for table in product(range(3),repeat=9):
    for i,xs in enumerate(product(range(3),repeat=2)):
        assert evaluate_table(table,xs)==table[i]
        functions+=1
# Every proper projection of each sum-class is full, but the relations differ.
shadows=0
for n in range(2,7):
    whole=set(product(range(3),repeat=n))
    for s in range(3):
        relation={x for x in whole if sum(x)%3==s}
        assert len(relation)==3**(n-1)
        for i in range(n):
            assert {x[:i]+x[i+1:] for x in relation}==set(product(range(3),repeat=n-1))
            shadows+=1
print(f'PASS {count} all-state rechart/gap checks, {products} shifted cyclic products, {mixed} mixed-radix products, 81 selectors, {functions} binary-table evaluations, {shadows} proper shadows')
