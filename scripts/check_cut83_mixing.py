#!/usr/bin/env python3
"""Local rational mixing on the original Cut80 affine-character carrier."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random
from check_cut80_affine_orientation import Term, parity, Refusal
from check_cut81_chart_portfolio import Budget
from check_cut82_guarded_orientation import cofaces


def transpose(A):return tuple(zip(*A))
def mul(A,B):return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in transpose(B)) for row in A)
def eye(n):return tuple(tuple(Q(i==j) for j in range(n)) for i in range(n))
def add(A,B,s=1):return tuple(tuple(a+s*b for a,b in zip(r,t)) for r,t in zip(A,B))
def scale(A,s):return tuple(tuple(s*a for a in row) for row in A)
def sign(x):return -1 if parity(x) else 1

def pauli(G,B):
    n=len(G);assert n and n&(n-1)==0 and all(len(r)==n for r in G)
    B.pay('walsh_acquisition',n**3)
    out=[]
    for u,v in product(range(n),repeat=2):
        c=sum(Q(G[x^u][x])*sign(v&x) for x in range(n))/n
        if c:out.append((u,v,c))
    return out

def mix(terms,axes,G,B,max_terms=256,max_pieces=4096):
    axes=tuple(axes);n=1<<len(axes)
    assert len(G)==n and len(set(axes))==len(axes)
    assert all(all(0<=j<t.m for j in axes) for t in terms)
    P=pauli(G,B)
    def lift(x):return sum(((x>>i)&1)<<j for i,j in enumerate(axes))
    # Coalesce directly in the target affine-character quotient before
    # materializing new Term objects. Cap distinct live keys separately.
    D={}
    for t in terms:
        if t.rows is None or not t.c:continue
        for u,v,c in P:
            B.pay('mix_quotient',1+t.m+2*len(t.rows))
            U,V=lift(u),lift(v);p=t.phase^V
            q=t.c*c*sign(p&U)
            rows=tuple((a,b^parity(a&U)) for a,b in t.rows)
            for a,b in rows:
                if p>>(a.bit_length()-1)&1:p^=a;q*=(-1 if b else 1)
            key=(t.m,rows,p);D[key]=D.get(key,Q(0))+q
            if not D[key]:del D[key]
            if len(D)>max_pieces:raise Refusal('live quotient cap')
    out=cofaces([Term(m,rows,p,c) for (m,rows,p),c in D.items()],B)
    if len(out)>max_terms:raise Refusal('retained term cap')
    return out,len(P)

# Literal original inverse path rows, in physical coordinates 0,1,2.
def embedding(k):
    r=(1,0,-1)
    return tuple(tuple(Q(prod(r[p[2*j if b>>j&1 else 2*j+1]] for j in range(k)),6**k) for b in range(1<<k)) for p in product(range(3),repeat=2*k))

def physical_lift(G,E,B):
    n=len(G);d=len(E);B.pay('physical_lift',4*d*d*n+4*d*n*n)
    return add(eye(d),scale(mul(mul(E,add(G,eye(n),-1)),transpose(E)),6**(n.bit_length()-1)))

def restrict_physical(A,E,B):
    d=len(E);n=len(E[0]);B.pay('physical_restriction',4*d*d*n+4*d*n*n)
    assert len(A)==d and all(len(r)==d for r in A)
    s=6**(n.bit_length()-1);assert mul(transpose(E),E)==scale(eye(n),Q(1,s))
    Y=mul(A,E);G=scale(mul(transpose(E),Y),s);L=add(Y,mul(E,G),-1)
    return G,L

def zero(A):return not any(x for row in A for x in row)

class Leakage(Refusal):
    def __init__(self,G,L):
        super().__init__('physical encoded-subspace leakage');self.logical=G;self.residual=L

def admit_physical(terms,axes,A,B,max_terms=256,max_pieces=4096):
    k=len(axes);B.pay('embedding_acquisition',9**k*2**k*(k+1))
    E=embedding(k);G,L=restrict_physical(A,E,B)
    if not zero(L):raise Leakage(G,L)
    return mix(terms,axes,G,B,max_terms,max_pieces)

def consumer_cut(gates,grams,B):
    """Bounded already-acquired common active block; no global oracle."""
    keep=[];removed=[];K=list(grams)
    for i in reversed(range(len(gates))):
        G=gates[i];n=len(G);B.pay('consumer_pull',2*len(K)*n**3)
        P=[mul(mul(transpose(G),A),G) for A in K]
        if P==K:removed.append(i)
        else:keep.append(i);K=P
    return tuple(reversed(keep)),tuple(reversed(removed)),K

def direct(terms,axes,G):
    m=terms[0].m;n=len(G);out=[Q(0)]*(1<<m)
    for x in range(1<<m):
        a=sum(((x>>j)&1)<<i for i,j in enumerate(axes));v=sum(t.value(x) for t in terms)
        for b in range(n):
            y=x^sum((((a^b)>>i)&1)<<j for i,j in enumerate(axes));out[y]+=G[b][a]*v
    return out

def main():
    rng=Random(83);checks=matrices=0
    for m in range(1,7):
        for k in range(1,min(m,3)+1):
            for _ in range(12):
                n=1<<k;axes=rng.sample(range(m),k)
                ts=[Term(m,[(rng.randrange(1<<m),rng.randrange(2)) for _ in range(rng.randrange(m+1))],rng.randrange(1<<m),Q(rng.randrange(-3,4),5)) for _ in range(2)]
                G=tuple(tuple(Q(rng.randrange(-2,3),rng.randrange(1,5)) for j in range(n)) for i in range(n))
                f=direct(ts,axes,G);out,_=mix(ts,axes,G,Budget(10**8),max_terms=4096)
                assert all(sum(t.value(x) for t in out)==v for x,v in enumerate(f));checks+=len(f);matrices+=1
    R=((Q(3,5),Q(-4,5)),(Q(4,5),Q(3,5)))
    E=embedding(1);B=Budget(10**8);A=physical_lift(R,E,B);G,L=restrict_physical(A,E,B)
    assert G==R and zero(L) and mul(transpose(A),A)==eye(9)
    # Same projected matrix does not certify no leakage: add an
    # orthogonal-complement rank-one term to the physical gate.
    e=tuple((row[0],) for row in E);w=tuple((Q(i==4),) for i in range(9))
    leak=add(A,mul(w,transpose(e)));G,L=restrict_physical(leak,E,B)
    assert G==R and not zero(L) and zero(mul(transpose(E),L))
    # A real orthogonal physical permutation may leak as well.
    P=list(eye(9));P[0],P[4]=P[4],P[0];P=tuple(P)
    assert mul(transpose(P),P)==eye(9) and not zero(restrict_physical(P,E,B)[1])
    t0=Term(1);out,_=admit_physical([t0],[0],A,B)
    assert [sum(t.value(x) for t in out) for x in range(2)]==direct([t0],[0],R)
    for bad in (leak,P):
        try:admit_physical([t0],[0],bad,B)
        except Leakage as e:assert not zero(e.residual)
        else:raise AssertionError('leakage admission')
    # Phase invisible to the middle left pin before mixing, not after.
    K=((Q(2),Q(0)),(Q(0),Q(0)));Z=((Q(1),Q(0)),(Q(0),Q(-1)))
    assert consumer_cut([Z],[K],B)[1]==(0,)
    assert consumer_cut([Z,R],[K],B)[1]==()
    assert consumer_cut([R],[eye(2)],B)[1]==(0,)
    f=((Q(1),),(Q(1),));a=mul(R,f);b=mul(mul(R,Z),f)
    assert mul(mul(transpose(a),K),a)==((Q(2,25),),)
    assert mul(mul(transpose(b),K),b)==((Q(98,25),),)
    # Matched backward pulls under general local mixing. Every omitted
    # gate must preserve all terminal quadratic forms, not one state.
    pulls=0
    for n in (2,4):
        for _ in range(30):
            gs=[tuple(tuple(Q(rng.randrange(-2,3),3) for j in range(n)) for i in range(n)) for j in range(3)]
            gs.insert(rng.randrange(4),scale(eye(n),-1));gs.insert(rng.randrange(5),eye(n))
            ks=[eye(n),tuple(tuple(Q(i==j==0) for j in range(n)) for i in range(n))]
            keep,removed,pulled=consumer_cut(gs,ks,B);assert len(removed)>=2
            def total(ids):
                A=eye(n)
                for j in ids:A=mul(gs[j],A)
                return A
            a,b=total(range(len(gs))),total(keep)
            for k,p in zip(ks,pulled):
                assert mul(mul(transpose(a),k),a)==p==mul(mul(transpose(b),k),b);pulls+=1
    # 31 logical pairs; rotations on one correlated bit, then inverse.
    m=31;t=Term(m,[(3,0)],4,Q(2,3));ts=[t];peak=1
    for _ in range(20):
        ts,_=mix(ts,[0],R,Budget(10**8));peak=max(peak,len(ts))
        ts,_=mix(ts,[0],transpose(R),Budget(10**8));assert len(ts)==1 and (ts[0].rows,ts[0].phase,ts[0].c)==(t.rows,t.phase,t.c)
    try:mix([t],[0],R,Budget(0))
    except Refusal:pass
    else:raise AssertionError('budget')
    try:mix([t],[0],R,Budget(10**8),max_pieces=1)
    except Refusal:pass
    else:raise AssertionError('live cap')
    # Feed actual mixed terms into the existing dual/product observer.
    from check_cut81_chart_portfolio import expand
    from check_cut79_binary_fibre import BinaryFibre
    from check_cut73_root_ticket import walk
    ts,_=mix([t],[0],R,Budget(10**8));f=expand(ts,'dual')
    groups=tuple((i,i+m) for i in range(m));T=BinaryFibre(groups,[k for k,c in f],[c for k,c in f])
    r=(1,0,-1)
    def exact(p):
        masks=[tuple(p[j] if j<len(p) else None for j in g) for g in groups]
        def local(mask):
            return [(x,y) for x,y in product(range(3),repeat=2) if all(a is None or a==b for a,b in zip(mask,(x,y)))]
        # Direct two-logical-bit inverse after the rotation on equality support.
        v=sum(sum(R[a][b]*r[(x,y)[1-a]]*r[(z,w)[1-b]] for a,b in product((0,1),repeat=2))**2 for (x,y),(z,w) in product(local(masks[0]),local(masks[1])))
        for j in range(2,m):
            v*=sum((r[y]+(-1 if j==2 else 1)*r[x])**2 for x,y in local(masks[j]))
        return Q(v)*Q(2,3)**2/6**(2*m)
    N=T.read(());assert Q(N,T.scale)==exact(())
    def read(p):
        z=T.read(p);assert Q(z,T.scale)==exact(p);return z
    p,lo,w,_=walk(2*m,N,N//2,read,T.advance);assert Q(w,T.scale)==exact(p) and T.reads==125
    print('depth62 mixed observation:',len(ts),'affine terms,',len(f),'dual products,',T.reads,'matched reads',flush=True)
    print('PASS',matrices,'rational local matrices,',checks,'exact amplitudes;',pulls,'backward Gram comparisons; lift/leakage, phase revival, 20 inverse closes; peak terms',peak,flush=True)
if __name__=='__main__':main()
