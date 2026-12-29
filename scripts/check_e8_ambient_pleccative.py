"""JMD/DASHI independent exact replay of original E8 ambient chart/readback.
Integer Eisenstein arithmetic; no Agda/Lean or native GPU acceptance.
"""
from itertools import product

Z=(0,0); ONE=(1,0)
U=(ONE,(0,1),(-1,-1))
PACK=((0,1,-1,-1,-1,0,0,0),(-1,1,-1,-1,1,-1,0,1),
      (-1,0,-1,1,0,-1,1,0),(1,-1,1,-1,1,-1,0,0),
      (0,0,0,0,1,-1,0,-1),(0,0,0,0,-1,-1,1,1),
      (0,0,0,0,-1,1,-1,-1),(0,0,0,0,0,0,-1,0))
UNPACK=((1,-1,0,0,0,1,0,1),(0,0,-1,-1,1,-1,1,0),
        (-1,-1,-1,1,0,1,0,0),(0,1,0,1,1,0,0,0),
        (0,0,0,0,0,1,1,0),(0,0,0,0,1,1,0,1),
        (0,0,0,0,0,0,0,-1),(0,0,0,0,1,0,1,-1))


def mat(M,x):return tuple(sum(a*b for a,b in zip(row,x))%3 for row in M)
def row(p):a,b,c,d=p;return (-b%3,a,-d%3,c)
def unrow(k):a,b,c,d=k;return (b,-a%3,d,-c%3)
def dot(x,y):return sum(a*b for a,b in zip(x,y))%3
def pair(p,z):a,b,c,d=p;e,f,g,h=z;return (a*f-b*e+c*h-d*g)%3
def add(x,y):return x[0]+y[0],x[1]+y[1]
def mul(x,y):a,b=x;c,d=y;return a*c-b*d,a*d+b*c-b*d
def coarse(x):a,b=x;return max(a,b)-max(b,0),max(a,b)-max(a,0)
def encode(x):return coarse(x),coarse((-x[0],-x[1]))
def decode(p):a,b=p;return a[0]-b[0],a[1]-b[1]
def total(xs):
    a=b=0
    for x,y in xs:a+=x;b+=y
    return a,b


def axis(f,k,inv=False):
    out={};sign=1 if inv else -1
    for t in product(range(3),repeat=3):
        ix=lambda j:t[:k]+(j,)+t[k:]
        for p in range(3):out[ix(p)]=total(mul(U[sign*p*j%3],f[ix(j)]) for j in range(3))
    return out


def tensor(f,inv=False):
    for k in (range(4) if inv else reversed(range(4))):f=axis(f,k,inv)
    if inv:
        assert all(a%81==b%81==0 for a,b in f.values())
        f={z:(a//81,b//81) for z,(a,b) in f.items()}
    return f


def main():
    words=list(product(range(3),repeat=4));ambient=list(product(range(3),repeat=8))
    assert all(mat(UNPACK,mat(PACK,x))==x and mat(PACK,mat(UNPACK,x))==x for x in ambient)
    assert len({mat(PACK,x) for x in ambient})==6561
    assert all(unrow(row(p))==p and row(unrow(p))==p for p in words)
    assert all(dot(row(p),z)==pair(p,z) for p in words for z in words)
    def field(x):
        j=sum(v*3**i for i,v in enumerate(x))
        return ((17*j+3)%53-26,(31*j+7)%47-23)
    count=0;wrong=0;direct=0
    for y in words:
        f={z:field(mat(PACK,y+z)) for z in words}
        F=tensor(f);marked={p:encode(F[row(p)]) for p in words}
        # Compare the actual symplectic character directly on selected fibres.
        if y in (words[0],words[40],words[-1]):
            for p in words:
                want=total(mul(U[-pair(p,z)%3],f[z]) for z in words)
                assert decode(marked[p])==want;direct+=1
        unmarked={k:decode(marked[unrow(k)]) for k in words}
        got=tensor(unmarked,True)
        for z in words:
            x=mat(PACK,y+z);label=mat(UNPACK,x)
            assert label==y+z and got[label[4:]]==field(x);count+=1
        if any(decode(marked[row(k)])!=F[k] for k in words):wrong+=1
    assert count==6561 and wrong>0
    print(f'PASS 6561 affine roundtrips; 6561 symplectic row identities; {direct} direct marked sums; {count} ambient readbacks; {wrong} wrong-permutation negative fibres')


if __name__=='__main__':main()
