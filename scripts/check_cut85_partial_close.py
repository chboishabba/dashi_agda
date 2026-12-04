"""Partial encoded reclosure on the actual Cut84 retained state."""
from fractions import Fraction as Q
from math import prod
from check_cut84_residual import State, overlap, W, Term, Refusal
from check_cut82_guarded_orientation import cofaces


def pair_leakage(S,B):
    """One coherent overlap acquisition per term pair, all active masks."""
    return _pair_leakage(S,B)


def _pair_leakage(S,B,H=None):
    k=len(S.active);r=len(S.outside);z=[Q(0)]*k
    for i,(a,v) in enumerate(S.terms):
        for j,(b,w) in enumerate(S.terms[i:],i):
            B.pay('pair_leakage_gram',(0 if H is not None else (r+1)**3)+len(v)*(3*k+1))
            c=(1 if i==j else 2)*(overlap(a,b) if H is None else H[i][j])/6**r
            if not c:continue
            for e,x in v.items():
                y=w.get(e,0)
                if not y:continue
                q=c*x*y*prod(Q(W[h],6) for h in e)
                for p in range(k):
                    if e[2*p:2*p+2] not in ((0,1),(1,0)):z[p]+=q
    assert all(x>=0 for x in z)
    return dict(zip(S.active,z))


def close_ready(S,B,cap=256,keep=()):
    """Close every witnessed-zero pair except explicitly retained axes.

    Nonzero pairs remain active. A fresh certificate is computed on S;
    no externally supplied or stale mass can authorize a projection.
    """
    return _close_from_masses(S,B,pair_leakage(S,B),cap,keep)


def _close_from_masses(S,B,masses,cap=256,keep=()):
    closed=tuple(j for j in S.active if masses[j]==0 and j not in keep)
    if not closed:return S,masses,closed
    active=tuple(j for j in S.active if j not in closed)
    outside=tuple(j for j in range(S.m) if j not in active)
    pos={j:i for i,j in enumerate(outside)}
    def lift(x):return sum(((x>>i)&1)<<pos[j] for i,j in enumerate(S.outside))
    cp=tuple(S.active.index(j) for j in closed)
    ap=tuple(S.active.index(j) for j in active)
    # Group proportional active vectors; coface reduction on the outside
    # is legitimate only when the same remaining active vector multiplies it.
    bank={}
    for t,v in S.terms:
        B.pay('partial_close',(S.m+1)**2*(len(v)+1))
        by={}
        for e,w in v.items():
            if any(e[2*i:2*i+2] not in ((0,1),(1,0)) for i in cp):continue
            bits=tuple(e[2*i] for i in cp)
            q=tuple(e[2*i+j] for i in ap for j in (0,1))
            by.setdefault(bits,{})[q]=w
        for bits,vv in by.items():
            pivot=next((w for w in vv.values() if w),None)
            if pivot is None:continue
            # Deterministic gauge: first nonzero sorted spectral label.
            pivot=next(w for e,w in sorted(vv.items()) if w)
            key=tuple((e,w/pivot) for e,w in sorted(vv.items()) if w)
            rows=[(lift(a),b) for a,b in t.rows]+[(1<<pos[j],b) for j,b in zip(closed,bits)]
            bank.setdefault(key,[]).append(Term(len(outside),rows,lift(t.phase),t.c*pivot))
    out=[]
    for key,ts in bank.items():
        out.extend((t,dict(key)) for t in cofaces(ts,B))
    return State(S.m,active,out,B,cap),masses,closed


def route_gate(S,axes,A,B,max_active=2,cap=256):
    """Reuse the current active gate; close safe pairs before/after it."""
    axes=tuple(axes)
    if len(set(S.active)|set(axes))>max_active:
        S,_,_=close_ready(S,B,cap,keep=axes)
    S=S.gate(axes,A,B,max_active,cap)
    return close_ready(S,B,cap)
