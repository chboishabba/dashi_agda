"""Exact outside span reduction using the original PNP fraction-free solve."""
from fractions import Fraction as Q
from dataclasses import dataclass
from check_cut84_residual import State, overlap, Refusal
from cut86_pnp_solve_psd import solve_psd


def key(S):
    # No hash assumption. Ordered original labelled outside chart.
    return (S.m, S.active, S.outside, tuple((t.m,t.rows,t.phase,t.c) for t,v in S.terms))


def gram(S,B):
    n=len(S.terms);r=len(S.outside);H=[[Q(0)]*n for _ in range(n)]
    for i,(a,_) in enumerate(S.terms):
        for j in range(i,n):
            B.pay('rank_overlap',(r+1)**3)
            H[i][j]=H[j][i]=overlap(a,S.terms[j][0])
    return H


@dataclass(frozen=True)
class Receipt:
    source: tuple
    basis: tuple
    columns: tuple  # one reconstruction column per original term


class SolverBudget:
    def __init__(self,B):self.B=B
    def pay(self,tag,n=1):self.B.pay(tag,n)


def _plan(S,H,B):
    n=len(H);I=[];cols=[];meter=SolverBudget(B)
    for j in range(n):
        G=[[H[a][b] for b in I] for a in I];b=[H[a][j] for a in I]
        c=solve_psd(G,b,meter) if I else []
        B.pay('rank_residual',1+len(I))
        residual=H[j][j]-sum(x*y for x,y in zip(b,c))
        assert residual>=0
        if residual:
            I.append(j);cols=[v+(Q(0),) for v in cols];c=[Q(0)]*(len(I)-1)+[Q(1)]
        cols.append(tuple(c))
    return Receipt(key(S),tuple(I),tuple(cols))


def _replay(S,R,H,B,cap):
    # A receipt supplied by a caller is not trusted. Literal key match
    # and the Gram acquired by the owning call verify every column.
    if R.source!=key(S):raise Refusal('rank receipt source mismatch')
    n=len(H);I=R.basis;k=len(I)
    if any(type(i) is not int or not 0<=i<n for i in I) or len(set(I))!=k or len(R.columns)!=n:
        raise Refusal('rank receipt shape')
    out=[{} for i in I]
    for j,c in enumerate(R.columns):
        if len(c)!=k or any(type(x) not in (int,Q) for x in c):raise Refusal('rank receipt column')
        B.pay('rank_verify',(k+1)**2)
        # Norm of F_j - sum_i c_i F_i. Does not assume the basis
        # independent or the normal equations were solved honestly.
        residual=H[j][j]-2*sum(x*H[i][j] for i,x in zip(I,c))+sum(x*y*H[i][l] for i,x in zip(I,c) for l,y in zip(I,c))
        if residual!=0:raise Refusal('rank receipt nonzero residual')
        v=S.terms[j][1]
        B.pay('rank_transfer',k*(len(v)+1))
        for i,x in enumerate(c):
            if not x:continue
            for e,w in v.items():
                z=out[i];z[e]=z.get(e,Q(0))+x*w
                if not z[e]:del z[e]
    return State(S.m,S.active,[(S.terms[j][0],v) for j,v in zip(I,out)],B,cap)


def plan(S,B):
    return _plan(S,gram(S,B),B)


def replay(S,R,B,cap=256):
    if R.source!=key(S):raise Refusal('rank receipt source mismatch')
    return _replay(S,R,gram(S,B),B,cap)


def reduce(S,B,cap=256):
    H=gram(S,B);R=_plan(S,H,B)
    return _replay(S,R,H,B,cap),R
