"""Rank-sensitive bordered factorization and witnessed active component observer."""
from fractions import Fraction as Q
from math import lcm,prod
from itertools import product
from check_cut84_residual import State,Refusal,ResidualObserver,PairTrellis,Cache,sites,physical,gram
from check_cut86_coherent_rank import key,Receipt,_replay
from check_cut87_shared_gram import ChartGram,bounds,Probe,Demand,local_reduce


def bordered(S,H,B,order=None):
    """Lazy symmetric Bareiss: acquire only pivot/column entries and diagonal."""
    n=len(H);order=tuple(range(n)) if order is None else tuple(order)
    assert sorted(order)==list(range(n));B.pay('border_scale',n*n+1)
    L=lcm(*(Q(x).denominator for row in H for x in row));A=[[int(L*x) for x in row] for row in H]
    I=[];P=[];R=[];cols={}
    def div(a,b):
        q,r=divmod(a,b);assert not r and q*b==a;return q
    for j in order:
        z=[];d=A[j][j]
        for t,i in enumerate(I):
            b=A[i][j]
            B.pay('border_column',t+2)
            for s in range(t):b=div(P[s]*b-R[s][i]*z[s],P[s-1] if s else 1)
            z.append(b);d=div(P[t]*d-b*b,P[t-1] if t else 1)
        assert d>=0
        for t,b in enumerate(z):R[t][j]=b
        if d:
            I.append(j);P.append(d);R.append({});cols[j]={j:Q(1)}
        else:
            c={}
            for t in reversed(range(len(I))):
                B.pay('border_backsolve',1+len(c));c[I[t]]=Q(z[t]-sum(R[t][i]*x for i,x in c.items()),P[t])
            cols[j]=c
    return Receipt(key(S),tuple(I),tuple(tuple(cols[j].get(i,Q(0)) for i in I) for j in range(n)))


def select_basis(S,B,D,probe_cap,cap=256,C=None):
    """Charge all probes; accept only a strict saving under Cut87 bounds."""
    if type(probe_cap) is not int or probe_cap<0:raise ValueError('probe cap')
    start=B.left
    if C is None:C=ChartGram(S,B)
    else:C.check(S,B)
    lo,hi=bounds(S,C,D,B);pre=start-B.left
    P=Probe(B,min(probe_cap,max(0,B.left-hi),max(0,lo-pre-1)))
    best=None
    def consider(U,V,name):
        nonlocal best
        _,upper=bounds(U,V,D,P)
        if best is None or upper<best[0]:best=(upper,U,V,name)
    try:
        if P.left:
            U,n=local_reduce(S,P,cap)
            if n:consider(U,C.subset(S,U,P),'local')
            # Stop immediately on a paid local win; do not buy rank unnecessarily.
            if best is None or pre+P.spent+best[0]>=lo:
                H=C.matrix(S,P);n=len(H)
                # More constrained functions often give narrower observable supports.
                # This is a proposal, not an optimal basis theorem.
                P.pay('basis_order',1+n*(1+len(S.outside)))
                orders=[tuple(sorted(range(n),key=lambda j:(-len(S.terms[j][0].rows),j))),tuple(range(n))]
                for order in dict.fromkeys(orders):
                    R=bordered(S,H,P,order);U=_replay(S,R,H,P,cap)
                    if len(U.terms)<len(S.terms):consider(U,C.subset(S,U,P),'bordered')
                    if best is not None and pre+P.spent+best[0]<lo:break
    except Refusal:pass
    if best is not None and pre+P.spent+best[0]<lo:
        upper,U,V,name=best;return U,V,(name,pre+P.spent,lo,upper)
    return S,C,('bypass',pre+P.spent,lo,hi)


def split_vector(v,k,i,B):
    """Exact rank-one flattening at pair i; absent sparse entries are zero."""
    B.pay('active_split',1+len(v)*(2*k+1))
    def cut(e):return e[2*i:2*i+2],e[:2*i]+e[2*i+2:]
    M={cut(e):w for e,w in v.items() if w}
    if not M:return None
    (a,b),p=min(M.items());u={x:w for (x,y),w in M.items() if y==b};z={y:w/p for (x,y),w in M.items() if x==a}
    B.pay('active_split_verify',len(u)*len(z))
    if len(M)!=len(u)*len(z) or any(M.get((x,y),0)!=s*t for x,s in u.items() for y,t in z.items()):return None
    return u,z


def components(S,B):
    """Common singleton splits, exactly verified on every coherent term."""
    B.pay('active_split_input',1+len(S.active)+sum(1+len(v) for t,v in S.terms))
    J=list(S.active);vs=[dict(v) for t,v in S.terms];parts=[];banks=[]
    i=0
    while len(J)>1 and i<len(J):
        q=[split_vector(v,len(J),i,B) for v in vs]
        if all(x is not None for x in q):
            parts.append((J.pop(i),));banks.append([x[0] for x in q]);vs=[x[1] for x in q];i=0
        else:i+=1
    parts.append(tuple(J));banks.append(vs)
    return tuple(parts),banks


class ComponentObserver(ResidualObserver):
    """Same physical mass/read/advance owner, independently masked active blocks."""
    def __init__(self,S,groups,B):
        self._init(S,groups,B,components(S,B))
    def _init(self,S,groups,B,plan):
        assert sorted(j for g in groups for j in g)==list(range(2*S.m))
        parts,banks=plan;self.parts=parts
        self.d=2*S.m;self.p=();self.reads=self.updates=self.divisions=0;self.B=B;self.peak=1;self.work=0
        r=len(S.outside);n=len(S.terms);self.scale=6**(2*r);fs=[];sites_by=[]
        for J,bank in zip(parts,banks):
            k=len(J);es=tuple(sites(2*k));B.pay('active_inverse',n*len(es)**2*(2*k+1))
            f=[physical(v,k) for v in bank];D=lcm(*(w.denominator for a in f for w in a.values()));self.scale*=D**2
            fs.append([{x:int(w*D) for x,w in a.items()} for a in f]);sites_by.append(es)
        self.h=[1]*n;self.pairs=[(a,b) for a in range(n) for b in range(a,n)];self.owner={};self.masks=[]
        for i,J in enumerate(parts+(S.outside,)):
            self.masks.append((None,)*(2*len(J)))
            for j,b in enumerate(J):
                for a,x in enumerate(groups[b]):self.owner[x]=(i,2*j+a)
        e=((1,0),(0,1));self.local={p:tuple(tuple(gram(a,b,p) for b in e) for a in e) for p in product((None,0,1,2),repeat=2)}
        self.tables=[]
        for a,b in self.pairs:
            t,u=S.terms[a][0],S.terms[b][0];rank=len(t.rows)+len(u.rows)
            B.pay('outside_trellis',16*(r+1)*(rank+1)**2);T=PairTrellis(t,u,range(r));tab=[]
            for J,f,es in zip(parts,fs,sites_by):
                def active(mask,a=a,b=b,f=f,es=es,k=len(J)):
                    B.pay('active_gram',len(es)*(2*k+1))
                    return sum(f[a][x]*f[b][x] for x in es if all(c is None or c==y for c,y in zip(mask,x)))
                tab.append(Cache(active))
            def outside(mask,T=T):return T.read(tuple(zip(mask[::2],mask[1::2])),self)
            self.tables.append(tab+[Cache(outside)])
        self.state=[]
        for tab in self.tables:
            vals=[t[p] for t,p in zip(tab,self.masks)];self.state.append((sum(v==0 for v in vals),prod(v for v in vals if v)))


def select_component_observer(S,groups,B,probe_cap):
    """One fixed nonzero-root ticket route; reserve the original before probing.
    Identical outside chart and original physical route imply identical outside
    trellis calls and product/readout charges. Compare only active work.
    """
    if type(probe_cap) is not int or probe_cap<0:raise ValueError('probe cap')
    start=B.left;C=ChartGram(S,B);_,reserve=bounds(S,C,Demand(observations=1),B)
    n=len(S.terms);k=len(S.active);p=n*(n+1)//2;a=9**k
    low=n*a*a*(2*k+1)+p*a*(2*k+1)
    pre=start-B.left;P=Probe(B,min(probe_cap,max(0,B.left-reserve),max(0,low-pre-1)))
    if P.left:
        try:
            plan=components(S,P);parts,_=plan
            P.pay('component_bounds',1+len(parts))
            upper=sum(n*81**len(J)*(2*len(J)+1)+(1+12*len(J))*p*9**len(J)*(2*len(J)+1) for J in parts)
        except Refusal:pass
        else:
            if len(parts)>1 and pre+P.spent+upper<low:
                O=ComponentObserver.__new__(ComponentObserver);O._init(S,groups,B,plan)
                return O,('components',pre+P.spent,low,upper)
    return ResidualObserver(S,groups,B),('bypass',pre+P.spent,low,None)
