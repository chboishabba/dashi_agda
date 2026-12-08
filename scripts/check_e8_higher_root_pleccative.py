"""JMD/DASHI independent exact higher-root coordinate and E8 phase replay.
Native cyclotomic.rs/e8_smith.rs own the implementation. No Rust receipt.
"""
from itertools import product
import numpy as np

D=np.array([[2,1,0,0,0,-1,0,-1],[1,3,1,-1,0,-1,-1,-2],[2,2,3,-1,-1,-1,-1,-3],[1,2,1,1,-1,-1,-1,-2],[1,1,1,0,1,-1,-1,-2],[1,1,0,0,0,1,-1,-1],[0,1,0,0,0,0,1,-1],[1,1,1,-1,0,-1,0,0]],dtype=object)
B=np.array([[1,-1,0,0,0,1,0,1],[-1,0,-1,1,0,1,1,2],[-2,-2,0,1,1,1,1,3],[-1,-2,-1,2,1,1,1,2],[-1,-1,-1,0,2,1,1,2],[-1,-1,0,0,0,2,1,1],[0,-1,0,0,0,0,2,1],[-1,-1,-1,1,0,1,0,3]],dtype=object)
G=np.array([[2,-1,0,0,0,0,0,0],[-1,2,-1,0,0,0,0,0],[0,-1,2,-1,0,0,0,-1],[0,0,-1,2,-1,0,0,0],[0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,0],[0,0,-1,0,0,0,0,2]],dtype=object)
R=np.array([[0,1,2,2],[2,1,2,2],[2,0,2,1],[1,2,1,2],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],dtype=object)
H=np.array([[1,0,0,0,0,-1,0,0],[1,0,0,0,0,-2,1,0],[0,1,0,0,0,0,-1,-1],[0,1,0,0,0,0,-2,-1],[0,0,1,0,-1,0,0,-1],[0,0,1,0,-2,1,0,-1],[0,0,0,1,-1,0,-1,0],[0,0,0,1,-2,0,-1,1]],dtype=object)
HI=np.array([[2,-1,1,-1,0,0,0,0],[1,-1,3,-2,1,-1,-1,1],[2,-2,2,-2,3,-2,-1,1],[1,-1,2,-2,1,-1,1,0],[1,-1,1,-1,1,-1,0,0],[1,-1,1,-1,0,0,0,0],[0,0,1,-1,0,0,0,0],[1,-1,1,-1,1,-1,-1,1]],dtype=object)
I=np.eye(8,dtype=object)

def coarse(x):
    a,b=x; m=max(a,b); return m-max(b,0),m-max(a,0)
def enc(x):return coarse(x),coarse(tuple(-v for v in x))
def dec(p):
    x=tuple(a-b for a,b in zip(*p))
    assert enc(x)==p
    return x
def encode(a,order):
    if order==1:return (enc((a[0],0)),)
    h=order//3
    return tuple(enc((a[j],a[j+h])) for j in range(h))
def decode(p,order):
    pairs=[dec(x) for x in p]
    if order==1:
        assert len(pairs)==1 and pairs[0][1]==0
        return (pairs[0][0],)
    assert len(pairs)==order//3
    return tuple(x[0] for x in pairs)+tuple(x[1] for x in pairs)
def scalar(x,order):return (x,)+(0,)*(0 if order==1 else 2*(order//3)-1)
def shift(a,e,order):
    if order==1:return a
    h=order//3; out=[0]*(2*h)
    for j,v in enumerate(a):
        k=(j+e)%order
        if k<2*h:out[k]+=v
        else:out[k-h]-=v;out[k-2*h]-=v
    return tuple(out)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sumv(xs,order):
    out=scalar(0,order)
    for x in xs:out=add(out,x)
    return out

def axis(f,shape,k,order,inverse=False):
    m=shape[k]; out={}
    for rest in product(*(range(s) for j,s in enumerate(shape) if j!=k)):
        ix=lambda j:rest[:k]+(j,)+rest[k:]
        for p in range(m):
            out[ix(p)]=sumv((shift(f[ix(j)],(-1 if inverse else 1)*p*j*(order//m),order) for j in range(m)),order)
    return out

def main():
    assert np.array_equal(H@HI,I) and np.array_equal(D@B,3*I)
    pairs=0;shifts=0
    for order in (1,3,9,27,81,243):
        for seed in range(5):
            a=tuple((j*19+seed*7)%31-15 for j in range(len(scalar(0,order))))
            p=encode(a,order); assert decode(p,order)==a;pairs+=len(p)
            for e in range(order):
                b=shift(decode(p,order),e,order); q=encode(b,order)
                assert decode(q,order)==b and shift(decode(q,order),-e,order)==a
                if order>1:
                    h=order//3; expected=[None]*h
                    for j in range(h):
                        k=(j+e)%h; carry=(j+e)//h%3
                        x,y=dec(p[j]); expected[k]=((x,y),(-y,x-y),(y-x,-x))[carry]
                    assert tuple(dec(x) for x in q)==tuple(expected)
                shifts+=1
    digits=[np.array([(i//3**j)%3 for j in range(4)],dtype=object) for i in range(81)]
    reps=[R@v for v in digits]
    Dp=[I];Bp=[I]
    for _ in range(10):Dp.append(D@Dp[-1]);Bp.append(B@Bp[-1])
    def address(i,n):
        x=np.zeros(8,dtype=object)
        for t in range(n):x+=Dp[t]@reps[i%81];i//=81
        return x
    phasechecks=0;outside=0;sparsechecks=0;selectedchecks=0
    for n in range(1,11):
        den=3**n; shape=tuple(3**((n+j%2)//2) for j in range(8)); order=max(shape);size=81**n
        rows=G@Bp[n]@HI
        for s in range(128):
            x=address((s*1009+17)%size,n); k=np.array([(s*(j+3)+j*j)%13-6 for j in range(8)],dtype=object)
            c=tuple(int(v%m) for v,m in zip(H@x,shape))
            r=rows.T@k; assert all(v*m%den==0 for v,m in zip(r,shape))
            freq=tuple(int(v*m//den%m) for v,m in zip(r,shape))
            e=sum(a*b*(order//m) for a,b,m in zip(c,freq,shape))%order
            raw=int(k@G@Bp[n]@x);assert (raw*order)%den==0
            index=(s*1009+17)%size
            row=(k@G@Bp[n])%den;acc=0
            for t in range(n):
                acc=(acc+int(row@reps[index%81]))%den;index//=81
                row=(row@D)%den
            assert acc==raw%den;sparsechecks+=1
            assert e==(raw*order//den)%order
            v=shift(scalar(1,order),e,order); assert decode(encode(v,order),order)==v
            if order>3 and e%(order//3):outside+=1
            phasechecks+=1
        # Full-range sparse indices, including highest admitted address.
        for s in range(8):
            k=I[s];row=(k@G@Bp[n])%den;table=[]
            for t in range(n):
                table.append([int(row@v)%den for v in reps]);row=(row@D)%den
            entries=[(0,2),(size//2,3),(size-1,-5)]
            got=scalar(0,order);want=scalar(0,order)
            for i,v in entries:
                j=i;acc=0
                for layer in table:
                    acc=(acc+layer[j%81])%den;j//=81
                assert acc*order%den==0
                got=add(got,shift(scalar(v,order),acc*order//den,order))
                raw=int(k@G@Bp[n]@address(i,n))
                want=add(want,shift(scalar(v,order),raw*order//den,order))
            assert decode(encode(got,order),order)==want;selectedchecks+=1
    dense=0;direct=0
    for n in (0,1,2):
        shape=tuple(3**((n+j%2)//2) for j in range(8));order=max(shape);size=81**n
        f={tuple(int(v%m) for v,m in zip(H@address(i,n),shape)):scalar(i%13-6,order) for i in range(size)}
        assert len(f)==size; F=f
        for k in range(8):F=axis(F,shape,k,order)
        for k in (tuple(0 for _ in shape),tuple(m-1 for m in shape)):
            want=sumv((shift(v,sum(a*b*(order//m) for a,b,m in zip(j,k,shape)),order) for j,v in f.items()),order)
            assert F[k]==want;direct+=1
        F={k:decode(encode(v,order),order) for k,v in F.items()}
        for k in reversed(range(8)):F=axis(F,shape,k,order,True)
        assert all(F[k]==tuple(size*v for v in x) for k,x in f.items());dense+=size
    print(f'PASS {pairs} coefficient-pair controls; {shifts} twiddle roundtrips; {phasechecks} actual Smith/Gram phase identities through depth 10 ({outside} outside Eisenstein subgroup); {sparsechecks} modular digit accumulations; {selectedchecks} sparse full-range selections; {dense} dense inverse readbacks; {direct} direct sums')
if __name__=='__main__':main()
