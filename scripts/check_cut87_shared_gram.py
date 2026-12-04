"""Shared exact chart Gram, source-local splits, single PSD elimination.
The continuation admission compares declared logical-cost bounds, not clocks.
"""
from fractions import Fraction as Q
from math import lcm
from dataclasses import dataclass
from check_cut84_residual import State, Term, normal, Refusal
from check_cut85_partial_close import _pair_leakage, _close_from_masses
from check_cut86_coherent_rank import key, gram, Receipt, _replay


def key_cost(S):
    return 1+S.m+sum(1+len(t.rows) for t,v in S.terms)


class ChartGram:
    """Literal outside chart, immutable acquired matrix; active vectors not keyed."""
    def __init__(self,S,B):
        B.pay('gram_bind',key_cost(S));self.source=key(S);self._H=None
    def check(self,S,B):
        B.pay('gram_bind',key_cost(S))
        if key(S)!=self.source:raise Refusal('shared Gram chart mismatch')
    def matrix(self,S,B):
        self.check(S,B)
        if self._H is None:self._H=tuple(map(tuple,gram(S,B)))
        return self._H
    def leakage(self,S,B):
        return _pair_leakage(S,B,self.matrix(S,B))
    def close(self,S,B,cap=256,keep=()):
        return _close_from_masses(S,B,self.leakage(S,B),cap,keep)
    def reduce(self,S,B,cap=256):
        H=self.matrix(S,B);R=factor_plan(S,H,B)
        return _replay(S,R,H,B,cap),R
    def subset(self,S,U,B):
        self.check(S,B);C=ChartGram(U,B)
        old={t:i for i,t in enumerate(self.source[3])}
        B.pay('gram_subset',len(U.terms)**2+1)
        if (self.source[:3]!=C.source[:3] or any(t not in old for t in C.source[3])):
            raise Refusal('not an outside subchart')
        I=[old[t] for t in C.source[3]]
        if self._H is not None:C._H=tuple(tuple(self._H[i][j] for j in I) for i in I)
        return C


def factor_plan(S,H,B):
    """One symmetric Bareiss factorization; reuse rows for all RHS.
    Same positive pivot / exact signed division invariant as PNP solve_psd.
    """
    n=len(H);B.pay('shared_factor_scale',n*n+1)
    L=lcm(*(Q(x).denominator for row in H for x in row))
    A=[[int(L*x) for x in row] for row in H];J=list(range(n));history=[];prev=1
    def exact(a,b):
        q,r=divmod(a,b);assert not r and q*b==a;return q
    while J:
        B.pay('shared_factor_pivot',len(J)**2)
        j=next((i for i in range(len(J)) if A[i][i]>0),None)
        if j is None:
            assert not any(x for row in A for x in row);break
        p=A[j][j];K=[i for i in range(len(J)) if i!=j]
        history.append((J[j],p,{J[i]:A[j][i] for i in K}))
        B.pay('shared_factor_eliminate',len(K)**2)
        A=[[exact(p*A[i][l]-A[i][j]*A[j][l],prev) for l in K] for i in K]
        J=[J[i] for i in K];prev=p
    I=tuple(j for j,p,row in history);cols=[]
    for j in range(n):
        if j in I:cols.append(tuple(Q(i==j) for i in I));continue
        c={}
        for i,p,row in reversed(history):
            B.pay('shared_factor_backsolve',1+len(c))
            c[i]=Q(row[j]-sum(row[l]*x for l,x in c.items()),p)
        cols.append(tuple(c[i] for i in I))
    return Receipt(key(S),I,tuple(cols))


def local_reduce(S,B,cap=256):
    """Actual parent = signed two child restrictions, all already present.
    No outside Gram or enumeration of affine support. Strictly fewer keys.
    """
    count=0
    while True:
        terms=S.terms;lookup={(t.m,t.rows,t.phase):i for i,(t,v) in enumerate(terms)}
        found=None
        for i,(t,v) in enumerate(terms):
            for u,_ in terms:
                B.pay('local_candidates',1+len(t.rows)+len(u.rows))
                if len(u.rows)!=len(t.rows)+1:continue
                for a,_ in u.rows:
                    B.pay('local_split',(len(t.rows)+2)**2)
                    children=[]
                    for b in (0,1):
                        child=Term(t.m,t.rows+((a,b),),t.phase,t.c)
                        if child.rows is None or len(child.rows)!=len(t.rows)+1:break
                        k,c=normal(child);j=lookup.get(k)
                        if j is None or j==i:break
                        children.append((j,c/terms[j][0].c))
                    if len(children)==2 and children[0][0]!=children[1][0]:
                        found=(i,children);break
                if found:break
            if found:break
        if not found:return S,count
        i,children=found;v=terms[i][1]
        B.pay('local_materialize',sum(1+len(w) for t,w in terms))
        out=[(t,dict(w)) for t,w in terms]
        B.pay('local_transfer',2*(len(v)+1))
        for j,c in children:
            for e,w in v.items():
                z=out[j][1];z[e]=z.get(e,Q(0))+c*w
        S=State(S.m,S.active,[a for j,a in enumerate(out) if j!=i],B,cap);count+=1


@dataclass(frozen=True)
class Demand:
    leakage: int=0
    observations: int=0
    def __post_init__(self):
        if any(type(x) is not int or x<0 for x in (self.leakage,self.observations)):
            raise ValueError('finite nonnegative continuation counts required')


def bounds(S,C,D,B=None):
    """Bounds on the declared existing logical counters, fixed chart/state.
    Observation is root plus two child reads and one advance per axis.
    No actual elapsed time, arbitrary changed state or gate cost promise.
    """
    n=len(S.terms);k=len(S.active);r=len(S.outside);d=2*S.m;p=n*(n+1)//2
    if B is not None:B.pay('continuation_bounds',1+n+(p*(r+1) if D.observations else 0))
    bind=key_cost(S);a=9**k
    # Exact leakage counter once the matrix has been acquired.
    leak=bind+sum((n-i)*len(v)*(3*k+1) for i,(t,v) in enumerate(S.terms))
    base=D.leakage*leak+(p*(r+1)**3 if D.leakage and C._H is None else 0)
    if not D.observations:return base,base
    # Mandatory observer charges for a complete nonzero-root route.
    low=n*a*a*(2*k+1)+p*a*(2*k+1)+3*d*(1+8*p)+(1+2*d)*(1+4*p)
    high=low+12*k*p*a*(2*k+1)
    for i,(t,_) in enumerate(S.terms):
        for u,_ in S.terms[i:]:
            h=len(t.rows)+len(u.rows);acq=16*(r+1)*(h+1)**2
            low+=acq+(4 if r else 0)
            # At prefix i the live paired residual width <= min(h,2i,2(r-i)).
            transitions=4*sum(1<<min(h,2*j,2*(r-j)) for j in range(r))
            high+=acq+(1+12*r)*transitions
    return base+D.observations*low,base+D.observations*high


class Probe:
    """All exploratory work charged; preserve original continuation reserve."""
    def __init__(self,B,limit):self.B=B;self.left=limit;self.spent=0
    def pay(self,tag,n):
        if n>self.left:raise Refusal('optional rank probe cap')
        self.B.pay(tag,n);self.left-=n;self.spent+=n


def select(S,B,D,probe_cap,cap=256,C=None):
    """Return chosen state and Gram owner, plus an explicit decision receipt.
    Sunk optional probes count against the original lower-bound comparison.
    A bypass never erases work already paid. No automatic future scheduling.
    """
    if type(probe_cap) is not int or probe_cap<0:raise ValueError('probe cap')
    start=B.left
    if C is None:C=ChartGram(S,B)
    else:C.check(S,B)
    lo,hi=bounds(S,C,D,B);preflight=start-B.left
    P=Probe(B,min(probe_cap,max(0,B.left-hi),max(0,lo-preflight-1)))
    if not P.left:return S,C,('bypass',P.spent,lo,hi,None,preflight)
    try:
        U,removed=local_reduce(S,P,cap)
        if removed:
            V=C.subset(S,U,P);_,upper=bounds(U,V,D,P)
            if preflight+P.spent+upper<lo:return U,V,('local',P.spent,lo,hi,upper,preflight)
        # Shared acquisition on the original chart only, no repeated solves.
        U,R=C.reduce(S,P,cap);V=C.subset(S,U,P);_,upper=bounds(U,V,D,P)
        if len(U.terms)<len(S.terms) and preflight+P.spent+upper<lo:
            return U,V,('factor',P.spent,lo,hi,upper,preflight)
    except Refusal:
        pass
    return S,C,('bypass',P.spent,lo,hi,None,preflight)
