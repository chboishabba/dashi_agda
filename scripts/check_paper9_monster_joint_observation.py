#!/usr/bin/env python3
"""Exact finite Hecke observation diagnostic; classical modular polynomial existence and Legendre criterion are inputs."""
from itertools import combinations
from functools import lru_cache
import json
import sympy as S
from sympy.matrices.normalforms import smith_normal_decomp
from check_paper9_monster_supersingular_atlas import OGG, supersingular
from check_paper9_monster_cycle_action import weight, multiplicities


def mul(a,b,N):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N+1)]


@lru_cache(None)
def phi(l):
    # Classical Phi_l is symmetric, monic in each variable, degree l+1,
    # and Phi_l(j(q),j(q^l))=0. Recover its unique integer coefficients
    # using an injective finite linear system, not a floating-point fit.
    d=l+1; M=l*d; N=M+24
    E=[1]+[240*sum(k**3 for k in range(1,n+1) if n%k==0) for n in range(1,N+1)]
    F=mul(mul(E,E,N),E,N)
    for k in range(1,N+1):
        for _ in range(24):
            for n in range(k,N+1): F[n]+=F[n-k]
    J=[F[n//l] if n%l==0 else 0 for n in range(N+1)]
    one=[1]+[0]*N
    X=[one]; Y=[one]
    for _ in range(d):
        X.append(mul(X[-1],F,N)); Y.append(mul(Y[-1],J,N))
    def term(i,j):
        k=M-i-l*j
        return [0]*k+mul(X[i],Y[j],N-k)
    pairs=[(i,j) for i in range(d) for j in range(i+1)]
    cols=[term(i,j) if i==j else [a+b for a,b in zip(term(i,j),term(j,i))] for i,j in pairs]
    rhs=[-a-b for a,b in zip(term(d,0),term(0,d))]
    B=S.Matrix(cols).T; b=S.Matrix(rhs)
    c,free=B[:M+1,:].gauss_jordan_solve(b[:M+1,:])
    assert not free.rows and B*c==b and all(v.q==1 for v in c)
    P={(d,0):1,(0,d):1}
    for (i,j),v in zip(pairs,c): P[i,j]=P[j,i]=int(v)
    return P


def roots(p,l,x,js):
    P=phi(l); c=[sum(v*pow(x,i,p) for (i,j),v in P.items() if j==k)%p for k in range(l+1,-1,-1)]
    out=[]
    for y in js:
        m=0
        while len(c)>1:
            q=[c[0]]
            for a in c[1:]: q.append((a+y*q[-1])%p)
            if q[-1]: break
            c=q[:-1]; m+=1
        out.append(m)
    assert c==[1] and sum(out)==l+1
    if l==2: assert out==multiplicities(p,x,js)
    return out


def decode(D,U,V,y):
    z=U*y; x=S.zeros(D.cols,1); kernel=[]
    for i in range(D.rows):
        d=D[i,i] if i<D.cols else 0
        if not d:
            if z[i]: return None,('zero-row',i,int(z[i]))
            if i<D.cols: kernel.append(V[:,i])
        elif z[i]%d: return None,('divisibility',i,int(z[i]),int(d))
        else: x[i]=z[i]//d
    return V*x,kernel


def smith(A,tests=False):
    D,U,V=smith_normal_decomp(A,domain=S.ZZ)
    assert U*A*V==D and abs(U.det())==abs(V.det())==1
    assert all(D[i,j]==0 for i in range(D.rows) for j in range(D.cols) if i!=j)
    diag=[abs(int(v)) for v in D.diagonal()]
    if not tests: return diag
    inv=U.inv(); rev=ref=0
    for i in range(A.cols):
        for sign in (-1,1):
            x=sign*S.eye(A.cols)[:,i]; y=A*x
            x0,K=decode(D,U,V,y)
            assert A*x0==y and all(A*k==S.zeros(A.rows,1) for k in K)
            assert all((V.inv()*(x-x0))[j]==0 for j,d in enumerate(diag) if d)
            rev+=1
    for i in range(A.rows):
        if i>=len(diag) or diag[i]!=1:
            x,why=decode(D,U,V,inv[:,i]); assert x is None and why[1]==i
            ref+=1
    return dict(diagonal=diag,U=U.tolist(),V=V.tolist(),reverse=rev,refusals=ref)


def main():
    levels=(2,3,5,7); blocks={}; comm=0; operators=0
    for p in OGG:
        ss=supersingular(p); assert all(b==0 for a,b in ss)
        js=sorted(a for a,b in ss); n=len(js); A={}; T={}
        if n==1: continue # no residual modes; bad-prime operators not imputed
        D=S.eye(n); E=S.eye(n)
        for i in range(1,n): D[0,i]=-1; E[0,i]=1
        B=D[:,1:]; W=S.diag(*(weight(p,j) for j in js)); G=B.T*W*B
        for l in levels:
            assert p!=l
            t=S.Matrix([roots(p,l,x,js) for x in js]).T
            a=(E*t*D)[1:,1:]; T[l]=t; A[l]=a
            assert S.ones(1,n)*t==(l+1)*S.ones(1,n) and W*t==t.T*W
            assert t*B==B*a and G*a==a.T*G
            operators+=1
        for l,m in combinations(levels,2):
            assert T[l]*T[m]==T[m]*T[l] and A[l]*A[m]==A[m]*A[l]; comm+=1
        blocks[p]=A
    results=[]
    for size in range(1,len(levels)+1):
        for ls in combinations(levels,size):
            ds=[d for A in blocks.values() for d in smith(S.Matrix.vstack(*(A[l] for l in ls)))]
            results.append(dict(levels=ls,rank_Q=sum(d!=0 for d in ds),rank_F3=sum(d%3!=0 for d in ds),primitive=all(d==1 for d in ds)))
    best=next(r['levels'] for r in results if r['primitive'])
    # Retain nonunit Smith input coordinates, not just the rational kernel.
    # Global packing can combine coprime obstructions across primes.
    def retained(t):
        D,U,V=smith_normal_decomp(t,domain=S.ZZ)
        assert U*t*V==D and abs(U.det())==abs(V.det())==1
        idx=[i for i,d in enumerate(D.diagonal()) if abs(d)!=1]
        rows=V.inv()[idx,:] if idx else S.zeros(0,t.cols)
        assert smith(S.Matrix.vstack(t,rows))==[1]*t.cols
        for i in range(t.cols):
            for sign in (-1,1):
                x=sign*S.eye(t.cols)[:,i]; z=U*t*x; r=rows*x
                y=S.Matrix([r[idx.index(j)] if j in idx else z[j]//D[j,j] for j in range(t.cols)])
                assert V*y==x
        # Any primitive lift needs at least max mod-prime nullity.
        ds=[abs(int(d)) for d in D.diagonal()]
        primes={2}|{p for d in ds if d>1 for p in S.factorint(d)}
        lower=max(sum(d%p==0 for d in ds) for p in primes)
        assert lower==len(idx)
        return dict(rows=rows.tolist(),minimum=lower,U=U.tolist(),V=V.tolist(),diagonal=ds,checks=2*t.cols)
    lifts={p:retained(A[2]) for p,A in blocks.items()}
    global_lift=retained(S.diag(*(A[2] for A in blocks.values())))
    assert global_lift['minimum']==5 and sum(r['minimum'] for r in lifts.values())==6
    receipts={p:smith(S.Matrix.vstack(*(A[l] for l in best)),True) for p,A in blocks.items()}
    print(json.dumps(dict(operators=operators,commutators=comm,subsets=results,minimum=best,receipts=receipts,operators_by_prime={p:{l:a.tolist() for l,a in A.items()} for p,A in blocks.items()},retention_by_prime=lifts,global_retention=global_lift),default=int))
    print('PASS',operators,comm,best,sum(r['reverse'] for r in receipts.values()),sum(r['refusals'] for r in receipts.values()))

if __name__=='__main__': main()
