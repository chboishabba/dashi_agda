"""Original binary-oriented ternary pants address and cyclotomic branch defect.
Classical cyclotomic mod-3 presentation; DASHI Base369 and pants address owners.
Coefficients use F3; no identification of monomial, unit or circle group laws.
"""
from random import Random
from itertools import product


def address(j,n):
    if not 0<=j<2*3**n:raise ValueError('outside binary-ternary frontier')
    b,r=divmod(j,3**n);ds=[]
    for _ in range(n):r,d=divmod(r,3);ds.append(d)
    return b,tuple(reversed(ds))


def index(a):
    b,ds=a
    for d in ds:b=3*b+d
    return b


def unit_address(a):
    b,ds=a;r=index((0,ds));q=3**(len(ds)+1)
    return (3*r+(1 if b==0 else -1))%q


def from_unit(a,n):
    q=3**(n+1);a%=q;s=1 if a%3==1 else -1 if a%3==2 else 0
    if not s:raise ValueError('not a unit')
    _,ds=address(((a-s)//3)%3**n,n)
    return (0 if s==1 else 1),ds


def frobenius(f,q):
    e=len(f);out=[0]*e
    for j in range((e+q-1)//q):out[q*j]=f[j]%3
    return out


def include(f,q):
    a=[0]*(q*len(f));a[::q]=f;return a


def reopen(b,q):return b[::q]


def defect(b,q):
    e=len(b)//q
    return [b[j]%3 if j%q else 0 for j in range(e)]


def sparse_split(b,q):
    """Exact residue-fibre decoder; each branch contains the original coefficients."""
    return tuple(b[r::q] for r in range(q))


def sparse_join(parts):
    return [x for z in zip(*parts) for x in z]


def check():
    from sympy import Matrix
    rng=Random(369);counts=dict(address=0,geometry=0,defect=0,optimal=0,composition=0)
    for n in range(8):
        e=2*3**n
        units=set()
        for j in range(e):
            a=address(j,n);assert index(a)==j;counts['address']+=1
            u=unit_address(a);units.add(u);assert from_unit(u,n)==a;counts['address']+=1
            for d in range(3):assert index((a[0],a[1]+(d,)))==3*j+d;counts['geometry']+=1
        assert units=={a for a in range(3**(n+1)) if a%3};counts['address']+=1
        for k in range(min(n+2,4)):
            q=3**k;assert sum(j%q!=0 for j in range(e))==e-(e+q-1)//q;counts['geometry']+=1
            for _ in range(8):
                f=[rng.randrange(3) for _ in range(e)];b=[rng.randrange(3) for _ in range(e*q)]
                assert reopen(include(f,q),q)==f;counts['defect']+=1
                assert include(frobenius(f,q),q)==frobenius(include(f,q),q);counts['defect']+=1
                r=reopen(frobenius(b,q),q);s=frobenius(reopen(b,q),q)
                assert [(x-y)%3 for x,y in zip(r,s)]==defect(b,q);counts['defect']+=1
                assert sparse_join(sparse_split(b,q))==b;counts['defect']+=1
                # Composition of retraction defects for the SAME F^q operator.
                # R2: length 3*q*e -> q*e; R1: q*e -> e.
                B=[rng.randrange(3) for _ in range(3*q*e)]
                comm=lambda f,step:[(x-y)%3 for x,y in zip(reopen(frobenius(f,q),step),frobenius(reopen(f,step),q))]
                lhs=comm(B,3*q);rhs=[(x+y)%3 for x,y in zip(reopen(comm(B,3),q),comm(reopen(B,3),q))]
                assert lhs==rhs;counts['composition']+=1
    # Independent exact matrix controls for all linear retractions in a tiny
    # coarse chart; plus random retractions at other q. Rank is over F3.
    def rank3(a):
        a=[list(map(lambda x:int(x)%3,r)) for r in a.tolist()];i=0
        for j in range(len(a[0])):
            p=next((k for k in range(i,len(a)) if a[k][j]),None)
            if p is None:continue
            a[i],a[p]=a[p],a[i];a[i]=[(x*pow(a[i][j],-1,3))%3 for x in a[i]]
            for k in range(i+1,len(a)):
                z=a[k][j];a[k]=[(x-z*y)%3 for x,y in zip(a[k],a[i])]
            i+=1
            if i==len(a):break
        return i
    for e,q in ((2,3),(6,3),(18,3),(6,9)):
        F=Matrix(e,e,lambda i,j:int(i==q*j));G=Matrix(e*q,e*q,lambda i,j:int(i==q*j))
        R0=Matrix(e,e*q,lambda i,j:int(j==q*i));minimum=e-(e+q-1)//q
        assert rank3(R0*G-F*R0)==minimum;counts['optimal']+=1
        free=[j for j in range(e*q) if j%q]
        vals=product(range(3),repeat=e*len(free)) if (e,q)==(2,3) else ([rng.randrange(3) for _ in range(e*len(free))] for _ in range(30))
        for v in vals:
            R=R0.copy()
            for j in free:
                for i in range(e):R[i,j]=v[free.index(j)*e+i]
            assert rank3(R*G-F*R)>=minimum;counts['optimal']+=1
    print('PASS',sum(counts.values()),counts)

if __name__=='__main__':check()
