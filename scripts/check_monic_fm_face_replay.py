"""Independent original-PD replay of the centered face compiler.
The reference materializes original coordinates, then applies the actual bar map.
"""
from itertools import product, combinations
from random import Random
from sympy.functions.combinatorial.numbers import stirling
from check_monic_fm_bar import Overlap, add, scale
from check_monic_fm_phase_original import phase, spow, exp_log, logbasis, tpow, wedge
from check_monic_fm_face_tensor import FaceTensor


def shapes(O,g,d):
    # Same finite shapes as original fibres, no ambient exponent enumeration.
    for n in range(3):
        A=O.chart(g,n)
        for s in (0,1):
            q=d+n-s
            if not 0<=q<=A.n or q>=A.J:continue
            def multi(k,left,prefix):
                if k==A.n:
                    if sum(prefix)+q >= (O.w if s==0 else 0):yield prefix
                    return
                for a in range(left+1):yield from multi(k+1,left-a,prefix+(a,))
            for I in combinations(range(A.n),q):
                for a in multi(0,A.J-1-q,()):yield n,s,I,a


def materialize(O,g,n,F):
    A=O.chart(g,n);t=len(O.m);half=pow(2,-1,A.mod);R={}
    for (I,e,a),v in F.items():
        E=list(e);E[t]=0
        P=A.mul(A.mon(E),A.mul(phase(A,t,e[t],a[t]),spow(A,t,-sum(e[t+1:]))))
        for i,j in enumerate(a):
            if not j or i==t:continue
            if i<t:Q=A.gamma(i,j)
            else:
                Q={}
                for k in range(j+1):
                    H={}
                    for r in range(k,A.J):H=add(H,logbasis(A,t,r),int(stirling(r,k,kind=2))*pow(-half,r,A.mod))
                    H=A.mul(H,A.mon(tuple(g*k*x for x in O.Z(A))))
                    H=A.mul(H,A.mul(A.gamma(i,j-k),exp_log(A,t,-half*(j-k))))
                    Q=add(Q,H)
            P=A.mul(P,Q)
        H=A.form(P)
        for i in I:
            if i<t:D=A.form(A.one(),(i,))
            elif i==t:D=A.form(tpow(A,t,-1),(t,))
            else:
                D=A.form(spow(A,t,-1),(i,))
                D=add(D,A.form(A.mul(A.mul(A.var(i),spow(A,t,-1)),tpow(A,t,-1)),(t,)),-half)
            H=wedge(A,H,D)
        R=add(R,H,v)
    return A.clean(R,A.out)


def check(inverse=None):
    # Production defaults to actual repository inverse; injection allows
    # replay with its exact extracted function if other modules unavailable.
    rng=Random(369);counts=dict(original=0,rows=0,zero=0,signed_rows=0)
    for M,g,N,v,unit in ((1,3,1,1,1),(1,5,1,1,1),(5,5,1,1,1),(125,25,1,1,1),(125,5,3,2,-7)):
        O=Overlap((M,M),({(0,0):5},{(0,0):unit}),0,1,v,N)
        C=FaceTensor(O,inverse,shapes);t=C.t
        for n in (1,2):
            A=O.chart(g,n)
            for i in range(n+1):
                # Include endpoint PD, phase form, endpoint form, mixed forms,
                # interior collisions, base carry and signed phase wraps.
                for _ in range(32):
                    I=tuple(sorted(rng.sample(range(A.n),rng.randrange(min(3,A.J)))))
                    a=[0]*A.n
                    for __ in range(rng.randrange(A.J-len(I))):a[rng.randrange(A.n)]+=1
                    e=[rng.randrange(m) for m in A.m];e[t]=rng.randrange(-g//2+1,g//2+1)
                    k=I,tuple(e),tuple(a)
                    F=materialize(O,g,n,{k:1});got=materialize(O,g,n-1,C.column(g,n,i,k));B=O.chart(g,n-1)
                    assert got==B.clean(O.face(g,n,i).apply(F),B.out),(M,g,N,n,i,k,got,B.clean(O.face(g,n,i).apply(F),B.out))
                    counts['original']+=1
                    if M==125 and counts['signed_rows']<12 and C.valid(n,k):
                        side=1;d=len(I)+side-n
                        for l,c in list(C.column(g,n,i,k).items())[:1]:
                            if not C.valid(n-1,l):continue
                            assert C.face_row(g,n,i,side,l).get(k,0)==c
                            counts['signed_rows']+=1
        if M==1:
            # Exhaustive source columns for a complete small chart (including
            # every zero row). No use of the inverse in the reference matrix.
            for n,i,side,d in ((1,0,1,0),(1,1,1,0),(1,0,0,0),(1,1,0,0),(2,0,1,0),(2,1,1,0),(2,2,1,0)):
                A=O.chart(g,n);B=O.chart(g,n-1);rows={}
                for nn,s,I,a in shapes(O,g,d):
                    if nn!=n or s!=side:continue
                    ranges=[range(m) if j!=t else range(-g//2+1,g//2+1) for j,m in enumerate(A.m)]
                    for e in product(*ranges):
                        k=I,e,a
                        if not C.valid(n,k):continue
                        for l,c in C.column(g,n,i,k).items():
                            if C.valid(n-1,l):rows.setdefault(l,{})[k]=c
                for nn,s,I,a in shapes(O,g,d+1):
                    if nn!=n-1 or s!=side:continue
                    ranges=[range(m) if j!=t else range(-g//2+1,g//2+1) for j,m in enumerate(B.m)]
                    for e in product(*ranges):
                        k=I,e,a
                        if not C.valid(n-1,k):continue
                        got=C.face_row(g,n,i,side,k);want=rows.get(k,{})
                        assert got==want,(n,i,side,k,got,want)
                        counts['rows']+=1;counts['zero']+=int(not want)
        print('original chart',M,g,N,v,unit,counts,flush=True)
    print('PASS',counts,'original PD and complete centered face-row controls')

def signed_high_check(inverse=None):
    O=Overlap((125,125),({(0,0):5},{(0,0):-7}),0,1,2,3)
    g=5;C=FaceTensor(O,inverse,shapes);count=0
    for side in (0,1):
        for n in (1,2):
            A=O.chart(g,n)
            for i in range(n+1):
                for I,a in [(I,a) for nn,s,I,a in shapes(O,g,1) if nn==n and s==side][:20]:
                    e=list(A.z);e[2]=-2
                    for j in range(3,A.n):e[j]=1
                    k=(I,tuple(e),a);V=C.column(g,n,i,k)
                    candidates=[(l,c) for l,c in V.items() if C.valid(n-1,l)]
                    if not candidates:continue
                    l,c=candidates[0];assert C.face_row(g,n,i,side,l).get(k,0)==c
                    assert materialize(O,g,n-1,V)==O.chart(g,n-1).clean(O.face(g,n,i).apply(materialize(O,g,n,{k:1})),125)
                    count+=1;break
    assert count==10
    print('PASS',count,'signed target high-precision row and original column pairs')

if __name__=='__main__':
    check();signed_high_check()
