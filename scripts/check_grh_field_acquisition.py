"""DASHI research reference: deterministic Berlekamp and trace-one towers.
Prime p is a precondition. SymPy is used only as an independent test oracle.
"""
from itertools import product
from collections import Counter


def trim(a,p):
    a=[x%p for x in a]
    while a and a[-1]==0: a.pop()
    return a


def sub(a,b,p):
    return trim([(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))],p)


def mul(a,b,p):
    if not a or not b: return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
    return trim(c,p)


def divrem(a,b,p):
    a=trim(a,p); b=trim(b,p); assert b
    q=[0]*max(0,len(a)-len(b)+1); inv=pow(b[-1],-1,p)
    while a and len(a)>=len(b):
        j=len(a)-len(b); c=a[-1]*inv%p; q[j]=c
        for i,x in enumerate(b): a[i+j]=(a[i+j]-c*x)%p
        a=trim(a,p)
    return trim(q,p),a


def monic(a,p):
    return trim([x*pow(a[-1],-1,p) for x in a],p) if a else []


def gcd(a,b,p):
    while b: a,b=b,divrem(a,b,p)[1]
    return monic(a,p)


def mpow(a,e,f,p):
    r=[1]; a=divrem(a,f,p)[1]
    while e:
        if e&1: r=divrem(mul(r,a,p),f,p)[1]
        e>>=1
        if e: a=divrem(mul(a,a,p),f,p)[1]
    return r


def rref(rows,p,ncols):
    rows=[r[:] for r in rows]; piv=[]
    for j in range(ncols):
        k=next((k for k in range(len(piv),len(rows)) if rows[k][j]),None)
        if k is None: continue
        i=len(piv); rows[i],rows[k]=rows[k],rows[i]
        z=pow(rows[i][j],-1,p); rows[i]=[v*z%p for v in rows[i]]
        for k,r in enumerate(rows):
            if k!=i and r[j]: rows[k]=[(x-r[j]*y)%p for x,y in zip(r,rows[i])]
        piv.append(j)
    return rows,piv


def kernel_basis(f,p):
    n=len(f)-1; xp=mpow([0,1],p,f,p); a=[1]; cols=[]
    for j in range(n):
        col=a+[0]*(n-len(a)); col[j]=(col[j]-1)%p; cols.append(col)
        a=divrem(mul(a,xp,p),f,p)[1]
    rows,piv=rref([list(row) for row in zip(*cols)],p,n)
    basis=[]
    for j in range(n):
        if j not in piv:
            v=[0]*n; v[j]=1
            for i,k in enumerate(piv): v[k]=-rows[i][j]%p
            basis.append(trim(v,p))
    return basis


def factor_squarefree(f,p):
    basis=kernel_basis(f,p); pieces=[f]
    for b in basis:
        out=[]
        for g in pieces:
            if len(g)==2: out.append(g); continue
            rem=g
            for c in range(p):
                h=gcd(rem,sub(b,[c],p),p)
                if len(h)>1:
                    out.append(h); rem,r=divrem(rem,h,p); assert not r
                if rem==[1]: break
            assert rem==[1]
        pieces=out
    assert len(pieces)==len(basis)
    return pieces


def factor(f,p):
    f=monic(trim(f,p),p); assert f
    if len(f)==1: return []
    der=trim([i*f[i] for i in range(1,len(f))],p)
    if not der:
        root=[f[i] for i in range(0,len(f),p)]
        return factor(root,p)*p
    g=gcd(f,der,p)
    if g==[1]: return factor_squarefree(f,p)
    q,r=divrem(f,g,p); assert not r
    return factor(g,p)+factor(q,p)


def trace(a,f,p):
    s=[]; t=a
    for _ in range(len(f)-1):
        s=sub(s,[-x for x in t],p); t=mpow(t,p,f,p)
    return s


def minpoly_full(a,f,p):
    # Solve a^n + sum c_i a^i=0 on the literal quotient carrier.
    n=len(f)-1; powers=[]; u=[1]
    for _ in range(n+1):
        powers.append(u+[0]*(n-len(u)))
        u=divrem(mul(u,a,p),f,p)[1]
    rows=[list(row[:-1])+[-row[-1]%p] for row in zip(*powers)]
    reduced,piv=rref(rows,p,n)
    assert piv==list(range(n))
    return [r[-1] for r in reduced]+[1]


def trace_one_tower(p,k):
    # f defines a trace-one generator a in F_(p^m), initially a=1.
    f=[p-1,1]; receipts=[]
    for _ in range(k):
        # f(X^p-X) defines alpha with alpha^p-alpha=a.
        g=[]; h=[0,p-1]+[0]*(p-2)+[1]
        for c in reversed(f): g=sub(mul(g,h,p),[-c],p)
        # a'=-a*alpha^(p-1), trace to the previous field equals a.
        ap=divrem(mul([-x for x in h],[0]*(p-1)+[1],p),g,p)[1]
        assert trace(ap,g,p)==[1]
        f=minpoly_full(ap,g,p)
        receipts.append(f)
    return receipts


def main():
    import sympy as S
    X=S.Symbol('X')
    def sp(a,p): return S.Poly.from_list(list(reversed(a)),X,modulus=p)
    count=0; repeated=0
    for p,dmax in [(2,7),(3,5),(5,3)]:
        for d in range(1,dmax+1):
            for a in product(range(p),repeat=d):
                f=list(a)+[1]; out=factor(f,p); rec=[1]
                for h in out:
                    assert sp(h,p).is_irreducible
                    rec=mul(rec,h,p)
                assert rec==f
                expected=Counter({tuple(int(c)%p for c in reversed(h.all_coeffs())):m for h,m in sp(f,p).factor_list()[1]})
                assert Counter(map(tuple,out))==expected
                repeated+=len(set(map(tuple,out)))<len(out); count+=1
    towers=0
    for p,k in [(2,5),(3,3),(5,2),(7,1)]:
        for i,f in enumerate(trace_one_tower(p,k),1):
            assert len(f)-1==p**i and sp(f,p).is_irreducible
            assert trace([0,1],f,p)==[1]
            towers+=1
    print(f'PASS factorizations={count} repeated={repeated} trace_one_tower_layers={towers}')


if __name__=='__main__': main()
